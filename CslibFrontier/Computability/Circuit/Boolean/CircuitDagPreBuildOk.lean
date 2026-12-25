/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPreRun
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPureBuilder
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSortInvariants
import CslibFrontier.Computability.Circuit.Boolean.CompareSwapCode

/-!
# Step budgets of the output-preimage machine at the nodes of a built circuit DAG

`PreExecBound` bounds the steps of the output-preimage machine `preRunStep` at one node of a
`Dag`, and the `preExecBound_*` rules of `CircuitDagPreRun` derive it at a node from its kind and
from bounds at its children. Some of these rules also need a bound on the number of outputs that
`Dag.outPreimagesDesc` lists at a child, and the output-descent machine of `CircuitDagOutRun`
needs its own budget `dagOutSteps`. This file bundles the three bounds at one node
(`PreNodeOk`), derives them for every node kind, and carries them through the traced bitonic
sorter builders of `CircuitDagSortBuilder` and through the reversed traced sorter
`DagState.buildUnsort`.

The output bound of `PreNodeOk` bounds only the answers that exist. A lookup through a substitution
node may answer `none`, so `Dag.OutPreBound`, which asks for an answer, need not hold there, and
the rules below bound the answers of a node from those of its children directly.

`AllPreNodesOk` says that every node below an index meets the global budgets `outSteps` and
`preSteps`. A builder lemma extends it over the nodes that the builder appends, and gives
`PreNodeOk` at the node it returns.

## Main definitions

* `PreNodeOk members D K outSteps cap i os B ps`: node `i` has output-descent budget `os`, its
  answers have at most `B` outputs, and the output-preimage machine with query `members`, descent
  budget `outSteps` and length cap `cap` answers within `ps` steps.
* `AllPreNodesOk members D K m outSteps cap preSteps`: every node below `m` has output-descent
  budget `outSteps` and machine step bound `preSteps`.

## Main results

The rules assume a `Dag` whose children precede their parents, with bounded wires and a valid
cache.

* `preNodeOk_leaf`, `preNodeOk_leaf_nodup`, `preNodeOk_wire`, `preNodeOk_wire_le`,
  `preNodeOk_wire_of_eq`, `preNodeOk_wire_inj`, `preNodeOk_shiftE`, `preNodeOk_subst`,
  `preNodeOk_propagate`, `preNodeOk_pi`: the bounds at nodes without children.
* `PreNodeOk.subst_zero`: a substitution with no input wires answers with no outputs.
* `preNodeOk_balanced`: the bounds at a balanced tree of copies of a family, at least one copy.
* `preNodeOk_parallel`, `preNodeOk_replicate`, `preNodeOk_append`, `preNodeOk_comp_allGates`,
  `preNodeOk_comp`, `preNodeOk_comp_max`, `preNodeOk_comp_of_out`: the bounds at a node from
  those at its children.
* `buildSortTrace_preNodeOk`, `buildBitonicSort_preNodeOk`: the traced bitonic sorter of depth `d`
  and the sorter that drops its controls have budgets quadratic in `d` and answers of at most one
  output, when `4 * max r 1 ≤ cap` for records of width `r`.
* `buildUnsort_preNodeOk`: the reversed traced sorter of depth `d` has budgets quadratic in `d` and
  answers of at most one output, when `6 * width + 6 ≤ cap` for records of width `width`.
-/

public section

namespace Cslib.Circuits.Boolean

open WireExpr (idE shiftE)
open scoped DagState

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]
  {members : F → ℕ → ℕ → ℕ → List ℕ} {D : Dag WireExpr SubstExpr F} {K : DagCache}

/-! ### Budgets at one node and below an index -/

/-- The budgets of node `i`: the output descent at `i` takes at most `os` steps, every answer of
`Dag.outPreimagesDesc` at `i` has at most `B` outputs, and the output-preimage machine with query
`members`, descent budget `outSteps` and length cap `cap` answers at `i` within `ps` steps. -/
structure PreNodeOk (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (outSteps cap i os B ps : ℕ) : Prop where
  /-- The output descent at `i` takes at most `os` steps. -/
  outS : dagOutSteps D i ≤ os
  /-- Every answer at `i`, with fuel above `i`, has at most `B` outputs. -/
  preB : ∀ fuel w osL, i < fuel → fuel ≤ D.nodes.length →
    D.outPreimagesDesc K D.allGates fuel i w = some osL → osL.length ≤ B
  /-- The output-preimage machine answers at `i` within `ps` steps. -/
  exec : PreExecBound members D K outSteps cap i ps

/-- Every node below `m` has output-descent budget `outSteps` and machine step bound `preSteps`. -/
@[expose] def AllPreNodesOk (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (m outSteps cap preSteps : ℕ) : Prop :=
  ∀ j < m, dagOutSteps D j ≤ outSteps ∧ PreExecBound members D K outSteps cap j preSteps

/-- The budgets of a node remain budgets when each is enlarged. -/
theorem PreNodeOk.mono {outSteps cap i os₁ os₂ B₁ B₂ ps₁ ps₂ : ℕ}
    (h : PreNodeOk members D K outSteps cap i os₁ B₁ ps₁)
    (hos : os₁ ≤ os₂) (hB : B₁ ≤ B₂) (hps : ps₁ ≤ ps₂) :
    PreNodeOk members D K outSteps cap i os₂ B₂ ps₂ :=
  ⟨h.outS.trans hos, fun f w os hf hfn he => (h.preB f w os hf hfn he).trans hB, h.exec.mono hps⟩

/-- A substitution with no input wires answers with no outputs, so its output bound drops to
zero. -/
theorem PreNodeOk.subst_zero {outSteps cap i m os B ps : ℕ} {ρ : SubstExpr}
    (h : PreNodeOk members D K outSteps cap i os B ps) (hx : D.nodes[i]? = some (.subst 0 m ρ)) :
    PreNodeOk members D K outSteps cap i os 0 ps :=
  ⟨h.outS, fun fuel w osL hi _ he => by
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx, Nat.not_lt_zero, ↓reduceIte, zero_add] at he
      split_ifs at he
      cases he; simp, h.exec⟩

private theorem AllPreNodesOk.push {s s' : DagState WireExpr SubstExpr F}
    {x : DagNode WireExpr SubstExpr F} {i outSteps cap preSteps os B ps : ℕ}
    (hAll : AllPreNodesOk members D K s.nodes.length outSteps cap preSteps)
    (hp : s.push x = (s', i)) (hNew : PreNodeOk members D K outSteps cap i os B ps)
    (hos : os ≤ outSteps) (hps : ps ≤ preSteps) :
    AllPreNodesOk members D K s'.nodes.length outSteps cap preSteps := by
  have hlen : s'.nodes.length = s.nodes.length + 1 := by
    simpa only [hp] using DagState.push_length s x
  have hi : i = s.nodes.length := by simpa only [hp] using DagState.push_index s x
  intro j hj
  rw [hlen] at hj
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | h
  · exact hAll j h
  · rw [h.trans hi.symm]
    exact ⟨hNew.outS.trans hos, hNew.exec.mono hps⟩

/-- Every node below the state after an append meets the global budgets, when every node below
the state before it does and the appended node has budgets within them. -/
theorem AllPreNodesOk.push_self {s : DagState WireExpr SubstExpr F}
    {x : DagNode WireExpr SubstExpr F} {outSteps cap preSteps os B ps : ℕ}
    (hAll : AllPreNodesOk members D K s.nodes.length outSteps cap preSteps)
    (hNew : PreNodeOk members D K outSteps cap (s.push x).2 os B ps)
    (hos : os ≤ outSteps) (hps : ps ≤ preSteps) :
    AllPreNodesOk members D K (s.push x).1.nodes.length outSteps cap preSteps :=
  hAll.push rfl hNew hos hps

-- Without substitutions below `i`, every lookup at `i` answers, so the bound is total.
private theorem PreNodeOk.outPreBound {outSteps cap i os B ps : ℕ}
    (h : PreNodeOk members D K outSteps cap i os B ps) (hns : D.noSubst.getD i false = true) :
    D.OutPreBound K i B := by
  intro fuel w hi hf
  obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.mp
    (Dag.outPreimagesDesc_isSome_of_noSubst (K := K) (AG := D.allGates) fuel i hi hns w)
  exact ⟨xs, hxs, h.preB fuel w xs hi hf hxs⟩

/-- A bound `D.OutPreBound K i B` bounds every answer that `Dag.outPreimagesDesc` gives at `i`
with fuel above `i`, as the field `PreNodeOk.preB` asks. -/
theorem Dag.OutPreBound.length_le {i B : ℕ} (hOut : D.OutPreBound K i B) :
    ∀ fuel w osL, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some osL → osL.length ≤ B :=
  fun f w os hf hfn he => by
    obtain ⟨os', h', hl⟩ := hOut f w hf hfn
    rw [he] at h'; cases h'; exact hl

omit [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
private theorem noSubst_leaf (hD : D.ChildrenEarlier) {i n : ℕ}
    {cd : List (Op × List ℕ) × List ℕ} (hx : D.nodes[i]? = some (.leaf n cd)) :
    D.noSubst.getD i false = true := by
  rw [hD.noSubst_eq hx]; rfl

omit [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
private theorem noSubst_wire (hD : D.ChildrenEarlier) {i n m : ℕ} {e : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m e)) : D.noSubst.getD i false = true := by
  rw [hD.noSubst_eq hx]; rfl

omit [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
private theorem noSubst_replicate (hD : D.ChildrenEarlier) {i n k c : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c)) (hc : D.noSubst.getD c false = true) :
    D.noSubst.getD i false = true := by
  rw [hD.noSubst_eq hx]; exact hc

omit [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
private theorem noSubst_append (hD : D.ChildrenEarlier) {i n c d : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hc : D.noSubst.getD c false = true) (hd : D.noSubst.getD d false = true) :
    D.noSubst.getD i false = true := by
  rw [hD.noSubst_eq hx]; simp only [DagNode.noSubstStep, hc, hd, Bool.and_self]

omit [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F] in
private theorem noSubst_comp (hD : D.ChildrenEarlier) {i n d c : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hd : D.noSubst.getD d false = true) (hc : D.noSubst.getD c false = true) :
    D.noSubst.getD i false = true := by
  rw [hD.noSubst_eq hx]; simp only [DagNode.noSubstStep, hd, hc, Bool.and_self]

-- Each output of the earlier part of a composition is looked up in the later part `d`, whose
-- answers have at most `Bd` outputs.
private theorem length_outPreimagesCollect_le {f d Bd : ℕ}
    (hd : ∀ w osL, D.outPreimagesDesc K D.allGates f d w = some osL → osL.length ≤ Bd) :
    ∀ ys zs, outPreimagesCollect (D.outPreimagesDesc K D.allGates f d) ys = some zs →
      zs.length ≤ ys.length * Bd
  | [], zs, hz => by simp only [outPreimagesCollect, Option.some.injEq] at hz; simp [← hz]
  | o :: rest, zs, hz => by
    rw [outPreimagesCollect] at hz
    split at hz
    · rename_i first tail hf ht
      cases hz
      rw [List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add (length_outPreimagesCollect_le hd rest tail ht) (hd o first hf)
    · cases hz

/-! ### The budgets at each node kind -/

section Nodes

variable (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D) {outSteps cap : ℕ}
include hD hB hK

/-- A leaf whose output count is at most `cap` has budgets one, its output count, and one. -/
theorem preNodeOk_leaf (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ) {i n : ℕ}
    {cd : List (Op × List ℕ) × List ℕ} (hx : D.nodes[i]? = some (.leaf n cd))
    (hcap : cd.2.length ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 cd.2.length 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   (Dag.outPreBound_leaf hx).length_le,
   preExecBound_leaf hD hB hK hx ((Dag.outPreBound_leaf hx).mono hcap)⟩

/-- A leaf with distinct outputs has budgets one, one and one when `1 ≤ cap`. -/
theorem preNodeOk_leaf_nodup (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ) {i n : ℕ}
    {cd : List (Op × List ℕ) × List ℕ} (hx : D.nodes[i]? = some (.leaf n cd))
    (hnd : cd.2.Nodup) (hcap : 1 ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 1 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   (Dag.outPreBound_leaf_nodup hx hnd).length_le,
   preExecBound_leaf hD hB hK hx ((Dag.outPreBound_leaf_nodup hx hnd).mono hcap)⟩

/-- A wiring with a non-degenerate wire map `e` with `e.fanout ≤ cap` has budgets one,
`e.fanout` and one. -/
theorem preNodeOk_wire (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ) {i n m : ℕ}
    {e : WireExpr} (hx : D.nodes[i]? = some (.wire n m e)) (hnd : e.Nondeg)
    (hfan : e.fanout ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 e.fanout 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   (Dag.outPreBound_wire hx hnd).length_le, preExecBound_wire hD hB hK hx hnd hfan⟩

/-- A non-degenerate wiring with `e.fanout ≤ F' ≤ cap` has budgets one, `F'` and one. -/
theorem preNodeOk_wire_le (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ)
    {i n m F' : ℕ} {e : WireExpr} (hx : D.nodes[i]? = some (.wire n m e)) (hnd : e.Nondeg)
    (hfan : e.fanout ≤ F') (hcap : F' ≤ cap) : PreNodeOk members D K outSteps cap i 1 F' 1 :=
  (preNodeOk_wire hD hB hK members outSteps cap hx hnd (hfan.trans hcap)).mono le_rfl hfan le_rfl

/-- A wiring whose wire map `e` is injective on its `m` outputs, and whose capped preimages below
`m` are its preimages, has budgets one, one and one. -/
theorem preNodeOk_wire_of_eq (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ)
    {i n m : ℕ} {e : WireExpr} (hx : D.nodes[i]? = some (.wire n m e))
    (hinj : ∀ a < m, ∀ b < m, e.eval a = e.eval b → a = b)
    (heq : ∀ w, wirePreimagesBounded e cap w m = e.preimages w m) :
    PreNodeOk members D K outSteps cap i 1 1 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   (Dag.outPreBound_wire_inj hx hinj).length_le, preExecBound_wire_of_eq hD hB hK hx heq⟩

/-- A wiring with a non-degenerate wire map `e` with `e.fanout ≤ cap`, injective on its `m`
outputs, has budgets one, one and one. -/
theorem preNodeOk_wire_inj (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ) {i n m : ℕ}
    {e : WireExpr} (hx : D.nodes[i]? = some (.wire n m e)) (hnd : e.Nondeg)
    (hfan : e.fanout ≤ cap) (hinj : ∀ a < m, ∀ b < m, e.eval a = e.eval b → a = b) :
    PreNodeOk members D K outSteps cap i 1 1 1 :=
  preNodeOk_wire_of_eq hD hB hK members outSteps cap hx hinj fun w =>
    wirePreimagesBounded_eq hnd hfan w m

/-- A substitution with a non-degenerate map `ρ` with `ρ.candFanout ≤ cap` has budgets one,
`ρ.candFanout` and one. -/
theorem preNodeOk_subst (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ) {i n m : ℕ}
    {ρ : SubstExpr} (hx : D.nodes[i]? = some (.subst n m ρ)) (hnd : ρ.Nondeg)
    (hfan : ρ.candFanout ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 ρ.candFanout 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   fun fuel w osL hi _ he => by
     cases fuel with
     | zero => omega
     | succ f =>
       simp only [Dag.outPreimagesDesc, hx] at he
       split_ifs at he
       · cases he; exact (SubstExpr.length_preimages_le hnd w m).trans ρ.fanout_le_candFanout
       · cases he; simp,
   preExecBound_subst hD hB hK hx hnd hfan⟩

/-- A propagation layer has budgets one, one and one when `1 ≤ cap`. -/
theorem preNodeOk_propagate (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ)
    {i count : ℕ} (hx : D.nodes[i]? = some (.propagate count)) (hcap : 1 ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 1 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   (Dag.outPreBound_propagate hx).length_le, preExecBound_propagate hD hB hK hx hcap⟩

/-- An appended family whose answers have at most `B ≤ cap` outputs has budgets one, `B` and one
when the query `members` agrees with `DagCodeFamilyPrev.inputMembers` on its input wires. -/
theorem preNodeOk_pi (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ) {i n k B : ℕ}
    {fam : F} (hx : D.nodes[i]? = some (.pi n k fam))
    (hmem : ∀ w < n, members fam n k w = DagCodeFamilyPrev.inputMembers fam n k w)
    (hOut : D.OutPreBound K i B) (hBcap : B ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 B 1 :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
   hOut.length_le, preExecBound_pi hD hB hK hx hmem (hOut.mono hBcap)⟩

/-- A balanced tree of `k ≥ 1` copies of a family, with at most `cap` outputs, has its output
descent as descent budget, its output count as output bound and machine budget one, when its
output descent fits in `outSteps`. -/
theorem preNodeOk_balanced (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ)
    {i n op unit k : ℕ} {fam : F} (hx : D.nodes[i]? = some (.balanced n op unit k fam))
    (hk : 1 ≤ k) (hcap : K.outputCount i ≤ cap) (hOS : dagOutSteps D i ≤ outSteps) :
    PreNodeOk members D K outSteps cap i (dagOutSteps D i) (K.outputCount i) 1 :=
  ⟨le_rfl, (Dag.outPreBound_balanced hx hk).length_le,
    preExecBound_balanced_pos hD hB hK hx hk hcap hOS⟩

/-- A parallel pair adds two to the larger descent and machine budgets of its children, and its
answers have at most the larger output bound of the children. -/
theorem preNodeOk_parallel {i n p a b osA osB Ba Bb psA psB : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (hA : PreNodeOk members D K outSteps cap a osA Ba psA)
    (hB' : PreNodeOk members D K outSteps cap b osB Bb psB) :
    PreNodeOk members D K outSteps cap i (max osA osB + 2) (max Ba Bb) (max psA psB + 2) := by
  have haLt : a < i := hD.lt hx (by simp [DagNode.children])
  have hbLt : b < i := hD.lt hx (by simp [DagNode.children])
  refine ⟨?_, ?_, preExecBound_parallel hD hB hK hx hA.exec hB'.exec⟩
  · rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
    have := hA.outS; have := hB'.outS; omega
  · intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx] at he
      split_ifs at he <;> first
        | exact (hA.preB f _ osL (by omega) (by omega) he).trans (le_max_left _ _)
        | (obtain ⟨xs, hv, rfl⟩ := Option.map_eq_some_iff.mp he
           simpa using (hB'.preB f _ xs (by omega) (by omega) hv).trans (le_max_right _ _))

/-- Copies of a node add two to its descent and machine budgets and keep its output bound. -/
theorem preNodeOk_replicate {i n k c osC Bc psC : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c))
    (hC : PreNodeOk members D K outSteps cap c osC Bc psC) :
    PreNodeOk members D K outSteps cap i (osC + 2) Bc (psC + 2) := by
  have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
  refine ⟨?_, ?_, preExecBound_replicate hD hB hK hx hC.exec⟩
  · rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]; have := hC.outS; omega
  · intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx] at he
      split_ifs at he <;> first
        | (obtain ⟨xs, hv, rfl⟩ := Option.map_eq_some_iff.mp he
           simpa using hC.preB f _ xs (by omega) (by omega) hv)
        | (cases he; simp)

/-- An append of parts with output bounds `Bc` and `Bd`, `Bc + Bd ≤ cap`, has output bound
`Bc + Bd`; it adds two to the larger descent budget and three to the sum of the machine budgets. -/
theorem preNodeOk_append {i n c d osC osD Bc Bd psC psD : ℕ}
    (hx : D.nodes[i]? = some (.append n c d))
    (hC : PreNodeOk members D K outSteps cap c osC Bc psC)
    (hD' : PreNodeOk members D K outSteps cap d osD Bd psD) (hBcap : Bc + Bd ≤ cap) :
    PreNodeOk members D K outSteps cap i (max osC osD + 2) (Bc + Bd) (psC + psD + 3) := by
  have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
  have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
  have hLen : ∀ fuel w osL, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some osL → osL.length ≤ Bc + Bd := by
    intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx] at he
      split at he
      · rename_i left right hleft hright
        cases he
        have hLc : left.length ≤ Bc := by
          split at hleft
          · exact hC.preB f w left (by omega) (by omega) hleft
          · cases hleft; simp
        have hLd : right.length ≤ Bd := by
          split_ifs at hright <;>
            first | exact hD'.preB f _ right (by omega) (by omega) hright | (cases hright; simp)
        rw [List.length_append, List.length_map]; exact Nat.add_le_add hLc hLd
      · cases he
  refine ⟨?_, hLen, preExecBound_append hD hB hK hx hC.exec hD'.exec
    fun f w os h₁ h₂ _ h₃ => (hLen f w os h₁ h₂ h₃).trans hBcap⟩
  rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
  have := hC.outS; have := hD'.outS; omega

/-- A composition whose later part `d` is marked in `Dag.allGates` keeps the output bound of `d`
and adds one to its machine budget. Its descent budget is the sum of those of `d` and of the
earlier part `c`, plus two. -/
theorem preNodeOk_comp_allGates {i n d c osD osC Bd psD : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hAG : D.allGates.getD d false = true)
    (hD' : PreNodeOk members D K outSteps cap d osD Bd psD) (hC : dagOutSteps D c ≤ osC) :
    PreNodeOk members D K outSteps cap i (osD + osC + 2) Bd (psD + 1) := by
  have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
  refine ⟨?_, ?_, preExecBound_comp_allGates hD hB hK hx hAG hD'.exec⟩
  · rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
    have := hD'.outS; omega
  · intro fuel w osL hi hfn he
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [Dag.outPreimagesDesc, hx, hAG, ↓reduceIte] at he
      split_ifs at he
      · exact hD'.preB f _ osL (by omega) (by omega) he
      · cases he; simp

/-- A composition whose answers have at most `B ≤ cap` outputs has output bound `B`, when its
earlier part `c` has output bound `Bc` and its later part `d` has descent budget `osD` and machine
budget `psD`. It adds two to the sum of the descent budgets, and its machine budget is that of `c`
plus `max Bc 1` lookups in `d`, plus two. -/
theorem preNodeOk_comp_of_out {i n d c osD osC Bc B psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hDo : dagOutSteps D d ≤ osD)
    (hDe : PreExecBound members D K outSteps cap d psD)
    (hC : PreNodeOk members D K outSteps cap c osC Bc psC)
    (hOut : ∀ fuel w osL, i < fuel → fuel ≤ D.nodes.length →
      D.outPreimagesDesc K D.allGates fuel i w = some osL → osL.length ≤ B) (hBcap : B ≤ cap) :
    PreNodeOk members D K outSteps cap i (osD + osC + 2) B (psC + max Bc 1 * (psD + 1) + 2) :=
  ⟨by rw [dagOutSteps_of_getElem? hD hx]; simp only [dagOutStepsStep]
      have := hC.outS; omega,
   hOut,
   preExecBound_comp hD hB hK hx hC.exec hDe hC.preB
     fun f w os h₁ h₂ h₃ => (hOut f w os h₁ h₂ h₃).trans hBcap⟩

/-- A composition whose earlier part `c` has output bound `Bc` and whose later part `d` has output
bound `Bd`, with `max Bd (Bc * Bd) ≤ cap`, has output bound `max Bd (Bc * Bd)`. It adds two to the
sum of the descent budgets, and its machine budget is that of `c` plus `max Bc 1` lookups in `d`,
plus two. -/
theorem preNodeOk_comp_max {i n d c osD osC Bd Bc psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hD' : PreNodeOk members D K outSteps cap d osD Bd psD)
    (hC : PreNodeOk members D K outSteps cap c osC Bc psC) (hcap : max Bd (Bc * Bd) ≤ cap) :
    PreNodeOk members D K outSteps cap i (osD + osC + 2) (max Bd (Bc * Bd))
      (psC + max Bc 1 * (psD + 1) + 2) := by
  have hdLt : d < i := hD.lt hx (by simp [DagNode.children])
  have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
  refine preNodeOk_comp_of_out hD hB hK hx hD'.outS hD'.exec hC (fun fuel w osL hi hfn he => ?_)
    hcap
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [Dag.outPreimagesDesc, hx] at he
    split_ifs at he
    · exact (hD'.preB f _ osL (by omega) (by omega) he).trans (le_max_left _ _)
    · cases he; simp
    · split at he
      · cases he
      · rename_i xs hcv
        obtain ⟨zs, hrv, rfl⟩ := Option.map_eq_some_iff.mp he
        exact ((List.dedup_sublist zs).length_le.trans (length_outPreimagesCollect_le
          (fun o os h => hD'.preB f o os (by omega) (by omega) h) xs zs hrv)).trans
          ((Nat.mul_le_mul_right Bd (hC.preB f w xs (by omega) (by omega) hcv)).trans
            (le_max_right _ _))

/-- A composition whose earlier part `c` has output bound `Bc ≥ 1` and whose later part `d` has
output bound `Bd`, with `Bc * Bd ≤ cap`, has output bound `Bc * Bd`. It adds two to the sum of the
descent budgets, and its machine budget is that of `c` plus `Bc` lookups in `d`, plus two. -/
theorem preNodeOk_comp {i n d c osD osC Bd Bc psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hD' : PreNodeOk members D K outSteps cap d osD Bd psD)
    (hC : PreNodeOk members D K outSteps cap c osC Bc psC) (hpos : 1 ≤ Bc)
    (hcap : Bc * Bd ≤ cap) :
    PreNodeOk members D K outSteps cap i (osD + osC + 2) (Bc * Bd) (psC + Bc * (psD + 1) + 2) := by
  have hmax : max Bd (Bc * Bd) = Bc * Bd := max_eq_right (Nat.le_mul_of_pos_left Bd hpos)
  have h := preNodeOk_comp_max hD hB hK hx hD' hC (hmax.trans_le hcap)
  rwa [hmax, max_eq_left hpos] at h

/-- An identity wiring has budgets one, one and one when `1 ≤ cap`. -/
theorem preNodeOk_idE (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ) {i n m : ℕ}
    (hx : D.nodes[i]? = some (.wire n m idE)) (hcap : 1 ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 1 1 :=
  preNodeOk_wire_le hD hB hK members outSteps cap hx
    (by simp [WireExpr.Nondeg]) (by simp [WireExpr.fanout]) hcap

/-- A shift wiring has budgets one, one and one when `1 ≤ cap`. -/
theorem preNodeOk_shiftE (members : F → ℕ → ℕ → ℕ → List ℕ) (outSteps cap : ℕ)
    {i n m s : ℕ} (hx : D.nodes[i]? = some (.wire n m (shiftE s))) (hcap : 1 ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 1 1 :=
  preNodeOk_wire_le hD hB hK members outSteps cap hx
    (by simp [WireExpr.Nondeg]) (by simp [WireExpr.fanout]) hcap

/-- A composition whose earlier part `c` answers with at most one output and whose later part `d`
has output bound `Bd ≤ cap` keeps that bound. It adds two to the sum of the descent budgets and
three to the sum of the machine budgets. -/
theorem preNodeOk_comp_one {i n d c osD osC Bd psD psC : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hD' : PreNodeOk members D K outSteps cap d osD Bd psD)
    (hC : PreNodeOk members D K outSteps cap c osC 1 psC) (hcap : Bd ≤ cap) :
    PreNodeOk members D K outSteps cap i (osD + osC + 2) Bd (psC + psD + 3) := by
  simpa only [one_mul, ← Nat.add_assoc] using
    preNodeOk_comp hD hB hK hx hD' hC le_rfl (by simpa using hcap)

end Nodes

/-! ### Fanouts of the sorter wirings -/

private theorem fanout_gatherExpr (n r : ℕ) : (DagSort.gatherExpr n r).fanout ≤ 4 * max r 1 := by
  simp only [DagSort.gatherExpr, WireExpr.fanout]; split_ifs <;> omega

private theorem fanout_layerScatterExpr (n r : ℕ) :
    (DagSort.layerScatterExpr n r).fanout ≤ 2 * max r 1 + 2 := by
  simp only [DagSort.layerScatterExpr, WireExpr.fanout]; split_ifs <;> omega

private theorem fanout_collectExpr (a b n r : ℕ) : (DagSort.collectExpr a b n r).fanout = 4 := by
  simp [DagSort.collectExpr, WireExpr.fanout]

private theorem fanout_unlayerGatherExpr (n r : ℕ) :
    (DagSort.unlayerGatherExpr n r).fanout ≤ 6 * r + 6 := by
  simp only [DagSort.unlayerGatherExpr, WireExpr.fanout]; split_ifs <;> omega

private theorem fanout_scatterExpr (n r : ℕ) :
    (DagSort.scatterExpr n r).fanout ≤ 2 * r + 2 := by
  simp only [DagSort.scatterExpr, WireExpr.fanout]; split_ifs <;> omega

private theorem fanout_selectExpr (a t r α β : ℕ) :
    (DagSort.selectExpr a t r α β).fanout = 2 := by
  simp [DagSort.selectExpr, WireExpr.fanout]

/-! ### Traced bitonic sorters -/

section SortBuilders

variable (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
  {outSteps cap preSteps : ℕ}
include hD hB hK

private theorem buildLayer_preNodeOk {r n cmp idx : ℕ} {st s : DagState WireExpr SubstExpr F}
    (hcap : 4 * max r 1 ≤ cap) (hOS : 9 ≤ outSteps) (hPS : 10 ≤ preSteps)
    (h : st.buildLayer r n cmp = (s, idx)) (hIn : s.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps)
    (hAGcmp : D.allGates.getD cmp false = true)
    (hCmp : PreNodeOk members D K outSteps cap cmp 1 1 1) :
    AllPreNodesOk members D K s.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap idx 9 1 10 := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hN1 := preNodeOk_wire hD hB hK members outSteps cap h1x (DagSort.nondeg_gatherExpr n r)
    ((fanout_gatherExpr n r).trans (by omega))
  have hN2 := preNodeOk_replicate hD hB hK h2x hCmp
  have hN3 :=
    preNodeOk_comp_allGates hD hB hK h3x (Dag.allGates_replicate hD h2x hAGcmp) hN2 hN1.outS
  have hN4 := preNodeOk_wire_inj hD hB hK members outSteps cap h4x
    (DagSort.nondeg_layerScatterExpr n r) ((fanout_layerScatterExpr n r).trans (by omega))
    (DagSort.injOn_eval_layerScatterExpr n r)
  have hN5 := preNodeOk_comp_one hD hB hK h5x hN4 hN3 (by omega)
  refine ⟨?_, hN5.mono (by omega) le_rfl (by omega)⟩
  refine ((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_ <;> omega

private theorem buildHalves_preNodeOk {a b n r l rt osL osR psL psR idx : ℕ}
    {st s : DagState WireExpr SubstExpr F}
    (hcap : 4 ≤ cap) (hOS : max osL osR + 5 ≤ outSteps) (hPS : max psL psR + 8 ≤ preSteps)
    (h : st.buildHalves a b n r l rt = (s, idx)) (hIn : s.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps)
    (hL : PreNodeOk members D K outSteps cap l osL 1 psL)
    (hR : PreNodeOk members D K outSteps cap rt osR 1 psR) :
    AllPreNodesOk members D K s.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap idx (max osL osR + 5) 1 (max psL psR + 8) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  peel_pushes hIn => [h1x, h2x, h3x]
  have hN1 := preNodeOk_parallel hD hB hK h1x hL hR
  have hN2 := preNodeOk_wire_inj hD hB hK members outSteps cap h2x
    (DagSort.nondeg_collectExpr a b n r) (by rw [fanout_collectExpr]; omega)
    (fun _ _ _ _ heq => DagSort.injective_eval_collectExpr a b n r heq)
  have hN3 := preNodeOk_comp_one hD hB hK h3x hN2 hN1 (by omega)
  refine ⟨?_, hN3.mono (by omega) le_rfl (by omega)⟩
  refine ((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_ <;> omega

private theorem buildChain_preNodeOk {input a b n m r fst snd osF osS psF psS idx : ℕ}
    {st s : DagState WireExpr SubstExpr F}
    (hcap : 1 ≤ cap) (hOS : osF + osS + 8 ≤ outSteps) (hPS : psF + psS + 14 ≤ preSteps)
    (h : st.buildChain input a b n m r fst snd = (s, idx)) (hIn : s.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps)
    (hF : PreNodeOk members D K outSteps cap fst osF 1 psF)
    (hS : PreNodeOk members D K outSteps cap snd osS 1 psS) :
    AllPreNodesOk members D K s.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap idx (osF + osS + 8) 1 (psF + psS + 14) := by
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hN1 := preNodeOk_idE hD hB hK members outSteps cap h1x hcap
  have hN2 := preNodeOk_parallel hD hB hK h2x hN1 hS
  have hN3 := preNodeOk_comp_one hD hB hK h3x hN2 hF hcap
  have hN4 := preNodeOk_idE hD hB hK members outSteps cap h4x hcap
  have hN5 := preNodeOk_comp_one hD hB hK h5x hN4 hN3 hcap
  refine ⟨?_, hN5.mono (by omega) le_rfl (by omega)⟩
  refine ((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_ <;> omega

private theorem buildSortTraceAux_preNodeOk {r cmpT cmpF : ℕ} (hcap : 4 * max r 1 ≤ cap)
    (hAGcT : D.allGates.getD cmpT false = true) (hAGcF : D.allGates.getD cmpF false = true)
    (hCmpT : PreNodeOk members D K outSteps cap cmpT 1 1 1)
    (hCmpF : PreNodeOk members D K outSteps cap cmpF 1 1 1) :
    ∀ d (st : DagState WireExpr SubstExpr F),
      25 * d * d + 50 * d + 1 ≤ outSteps →
      35 * d * d + 70 * d + 1 ≤ preSteps →
      (DagState.buildSortTraceAux r cmpT cmpF d st).1.InDag D →
      AllPreNodesOk members D K st.nodes.length outSteps cap preSteps →
      let res := DagState.buildSortTraceAux r cmpT cmpF d st
      AllPreNodesOk members D K res.1.nodes.length outSteps cap preSteps ∧
        PreNodeOk members D K outSteps cap res.2.1 (25 * d + 1) 1 (35 * d + 1) ∧
        PreNodeOk members D K outSteps cap res.2.2.1 (25 * d + 1) 1 (35 * d + 1) ∧
        PreNodeOk members D K outSteps cap res.2.2.2.1 (25 * d * d + 50 * d + 1) 1
          (35 * d * d + 70 * d + 1) ∧
        PreNodeOk members D K outSteps cap res.2.2.2.2 (25 * d * d + 50 * d + 1) 1
          (35 * d * d + 70 * d + 1)
  | 0, st, hOS, hPS, hIn, hAll => by
    peel_pushes hIn => [h1x]
    have hN1 := preNodeOk_idE hD hB hK members outSteps cap h1x (by omega)
    exact ⟨hAll.push_self hN1 (by omega) (by omega), hN1, hN1, hN1, hN1⟩
  | d + 1, st, hOS, hPS, hIn, hAll => by
    refine DagState.buildSortTraceAux_succ_cases hIn ?_
    clear hIn
    intro n mt stz s0 mT mF sT sF hr0 hIn0 s1 lT hr1 hIn1 s2 lF hr2 hIn2
      s3 hmT hr3 hIn3 s4 hmF hr4 hIn4 s5 mT' hr5 hIn5 s6 mF' hr6 hIn6
      s7 hs hr7 hIn7 s8 sT' hr8 hIn8 s9 sF' hr9 hIn hres
    rw [hres]
    clear hres
    have hOSstep : 25 * (d + 1) * (d + 1) + 50 * (d + 1) + 1 = 25 * d * d + 100 * d + 76 := by ring
    have hPSstep : 35 * (d + 1) * (d + 1) + 70 * (d + 1) + 1 = 35 * d * d + 140 * d + 106 := by ring
    obtain ⟨hA0, hNmT, hNmF, hNsT, hNsF⟩ := buildSortTraceAux_preNodeOk hcap
      hAGcT hAGcF hCmpT hCmpF d st (by omega) (by omega) (by rw [hr0]; exact hIn0) hAll
    rw [hr0] at hA0 hNmT hNmF hNsT hNsF
    obtain ⟨hA1, hNlT⟩ := buildLayer_preNodeOk hD hB hK hcap (by omega) (by omega)
      hr1 hIn1 hA0 hAGcT hCmpT
    obtain ⟨hA2, hNlF⟩ := buildLayer_preNodeOk hD hB hK hcap (by omega) (by omega)
      hr2 hIn2 hA1 hAGcF hCmpF
    obtain ⟨hA3, hNhmT⟩ := buildHalves_preNodeOk hD hB hK (by omega) (by omega) (by omega)
      hr3 hIn3 hA2 hNmT hNmT
    obtain ⟨hA4, hNhmF⟩ := buildHalves_preNodeOk hD hB hK (by omega) (by omega) (by omega)
      hr4 hIn4 hA3 hNmF hNmF
    obtain ⟨hA5, hNmT'⟩ := buildChain_preNodeOk hD hB hK (by omega) (by omega) (by omega)
      hr5 hIn5 hA4 hNlT hNhmT
    obtain ⟨hA6, hNmF'⟩ := buildChain_preNodeOk hD hB hK (by omega) (by omega) (by omega)
      hr6 hIn6 hA5 hNlF hNhmF
    obtain ⟨hA7, hNhs⟩ := buildHalves_preNodeOk hD hB hK (by omega) (by omega) (by omega)
      hr7 hIn7 hA6 hNsT hNsF
    obtain ⟨hA8, hNsT'⟩ := buildChain_preNodeOk hD hB hK (by omega) (by omega) (by omega)
      hr8 hIn8 hA7 hNhs hNmT'
    obtain ⟨hA9, hNsF'⟩ := buildChain_preNodeOk hD hB hK (by omega) (by omega) (by omega)
      hr9 hIn hA8 hNhs hNmF'
    exact ⟨hA9, hNmT'.mono (by omega) le_rfl (by omega), hNmF'.mono (by omega) le_rfl (by omega),
      hNsT'.mono (by omega) le_rfl (by omega), hNsF'.mono (by omega) le_rfl (by omega)⟩

/-- **The traced bitonic sorter.** Let `D` have its children before their parents and bounded
wires, and let `K` be a valid cache for it. Let every node of the state `st` meet the global
budgets `outSteps` and `preSteps`, and let the state after `DagState.buildSortTrace` for records of
width `r` and depth `d` sit in `D`. If `4 * max r 1 ≤ cap` and the global budgets are at least
`25 * d * d + 50 * d + 1` and `35 * d * d + 70 * d + 1`, every appended node meets them, and the
sorter has these budgets and answers of at most one output. -/
theorem buildSortTrace_preNodeOk {k r d : ℕ} {key : Fin k → Fin r}
    {st : DagState WireExpr SubstExpr F} (hcap : 4 * max r 1 ≤ cap)
    (hOS : 25 * d * d + 50 * d + 1 ≤ outSteps) (hPS : 35 * d * d + 70 * d + 1 ≤ preSteps)
    (hIn : (st.buildSortTrace key d).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildSortTrace key d).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildSortTrace key d).2
        (25 * d * d + 50 * d + 1) 1 (35 * d * d + 70 * d + 1) := by
  have hIn2 := ((PureBuilder.buildSortTraceAux ..).extends _).inDag hIn
  peel_pushes hIn2 => [h1x, h2x]
  have hN1 := preNodeOk_leaf_nodup hD hB hK members outSteps cap h1x
    (bitonicSortTraceCircuit.nodup_pair_code_snd _ true) (by omega)
  have hN2 := preNodeOk_leaf_nodup hD hB hK members outSteps cap h2x
    (bitonicSortTraceCircuit.nodup_pair_code_snd _ false) (by omega)
  obtain ⟨hA3, _, _, hNsT, _⟩ := buildSortTraceAux_preNodeOk hD hB hK hcap
    (Dag.allGates_leaf hD h1x (bitonicSortTraceCircuit.le_of_mem_comparator_code_snd key true))
    (Dag.allGates_leaf hD h2x (bitonicSortTraceCircuit.le_of_mem_comparator_code_snd key false))
    hN1 hN2 d _ hOS hPS hIn
    ((hAll.push_self hN1 (by omega) (by omega)).push_self hN2 (by omega) (by omega))
  exact ⟨hA3, hNsT⟩

/-- **The bitonic sorter.** Under the conditions of `buildSortTrace_preNodeOk`, with global budgets
of at least `25 * d * d + 50 * d + 4` and `35 * d * d + 70 * d + 5`, every node that
`DagState.buildBitonicSort` appends meets them, and the sorter has these budgets and answers of at
most one output. -/
theorem buildBitonicSort_preNodeOk {k r d : ℕ} {key : Fin k → Fin r}
    {st : DagState WireExpr SubstExpr F} (hcap : 4 * max r 1 ≤ cap)
    (hOS : 25 * d * d + 50 * d + 4 ≤ outSteps) (hPS : 35 * d * d + 70 * d + 5 ≤ preSteps)
    (hIn : (st.buildBitonicSort key d).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildBitonicSort key d).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildBitonicSort key d).2
        (25 * d * d + 50 * d + 4) 1 (35 * d * d + 70 * d + 5) := by
  peel_pushes hIn => [h2x, h3x]
  obtain ⟨hA1, hNsrt⟩ :=
    buildSortTrace_preNodeOk hD hB hK (d := d) hcap (by omega) (by omega) hIn hAll
  have hN2 := preNodeOk_shiftE hD hB hK members outSteps cap h2x (by omega)
  have hN3 := preNodeOk_comp_one hD hB hK h3x hN2 hNsrt (by omega)
  exact ⟨(hA1.push_self hN2 (by omega) (by omega)).push_self hN3 (by omega) (by omega),
    hN3.mono (by omega) le_rfl (by omega)⟩

/-! ### Reversed layers and pairings of halves -/

-- The gather wiring of a reversed layer has budgets one, one and one, also at width 0, where its
-- slope-zero pieces lie in a branch that no output reaches.
private theorem preNodeOk_unlayerGather {i k n r : ℕ}
    (hx : D.nodes[i]? = some (.wire k (n * (2 + (r + r))) (DagSort.unlayerGatherExpr n r)))
    (hcap : 6 * r + 6 ≤ cap) : PreNodeOk members D K outSteps cap i 1 1 1 := by
  have hinj : ∀ a < n * (2 + (r + r)), ∀ b < n * (2 + (r + r)),
      (DagSort.unlayerGatherExpr n r).eval a = (DagSort.unlayerGatherExpr n r).eval b → a = b :=
    fun _ ha _ hb h => DagSort.injOn_eval_unlayerGatherExpr n r ha hb h
  have hfan := (fanout_unlayerGatherExpr n r).trans hcap
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨by rw [dagOutSteps_of_getElem? hD hx]; exact le_rfl,
      (Dag.outPreBound_wire_inj hx hinj).length_le, preExecBound_wire_of_eq hD hB hK hx
        (wirePreimagesBounded_cond_eq (fun j _ => by omega) (by simp [WireExpr.Nondeg]) hfan hinj)⟩
  · exact preNodeOk_wire_inj hD hB hK members outSteps cap hx
      (DagSort.nondeg_unlayerGatherExpr hr) hfan hinj

-- A reversed comparator layer adds a constant to the budgets of its switch `sw`.
private theorem buildUnlayer_preNodeOk {r n sw osS psS : ℕ} {st : DagState WireExpr SubstExpr F}
    (hcap : 6 * r + 6 ≤ cap) (hOS : osS + 8 ≤ outSteps) (hPS : psS + 7 ≤ preSteps)
    (hIn : (st.buildUnlayer r n sw).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps)
    (hNSsw : D.noSubst.getD sw false = true) (hAGsw : D.allGates.getD sw false = true)
    (hSw : PreNodeOk members D K outSteps cap sw osS 1 psS) :
    AllPreNodesOk members D K (st.buildUnlayer r n sw).1.nodes.length outSteps cap preSteps ∧
      D.noSubst.getD (st.buildUnlayer r n sw).2 false = true ∧
      PreNodeOk members D K outSteps cap (st.buildUnlayer r n sw).2 (osS + 8) 1 (psS + 7) := by
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hN1 := preNodeOk_unlayerGather hD hB hK (members := members) (outSteps := outSteps) h1x hcap
  have hN2 := preNodeOk_replicate hD hB hK h2x hSw
  have hN3 :=
    preNodeOk_comp_allGates hD hB hK h3x (Dag.allGates_replicate hD h2x hAGsw) hN2 hN1.outS
  have hN4 := preNodeOk_wire_inj hD hB hK members outSteps cap h4x (DagSort.nondeg_scatterExpr n r)
    ((fanout_scatterExpr n r).trans (by omega)) (DagSort.injOn_eval_scatterExpr n r)
  have hN5 := preNodeOk_comp_one hD hB hK h5x hN4 hN3 (by omega)
  refine ⟨?_, noSubst_comp hD h5x (noSubst_wire hD h4x)
      (noSubst_comp hD h3x (noSubst_replicate hD h2x hNSsw) (noSubst_wire hD h1x)),
    hN5.mono (by omega) le_rfl (by omega)⟩
  refine ((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_ <;> omega

-- A reversed pairing of halves adds a constant to the larger budgets of its halves.
private theorem buildUnhalves_preNodeOk {a b n r l rt osL osR psL psR : ℕ}
    {st : DagState WireExpr SubstExpr F}
    (hcap : 2 ≤ cap) (hOS : max osL osR + 8 ≤ outSteps) (hPS : max psL psR + 14 ≤ preSteps)
    (hIn : (st.buildUnhalves a b n r l rt).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps)
    (hNSl : D.noSubst.getD l false = true) (hNSr : D.noSubst.getD rt false = true)
    (hL : PreNodeOk members D K outSteps cap l osL 1 psL)
    (hR : PreNodeOk members D K outSteps cap rt osR 1 psR) :
    AllPreNodesOk members D K (st.buildUnhalves a b n r l rt).1.nodes.length outSteps cap
        preSteps ∧
      D.noSubst.getD (st.buildUnhalves a b n r l rt).2 false = true ∧
      PreNodeOk members D K outSteps cap (st.buildUnhalves a b n r l rt).2
        (max osL osR + 8) 1 (max psL psR + 14) := by
  dsimp only [DagState.buildUnhalves] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x]
  have hN1 := preNodeOk_wire_inj hD hB hK members outSteps cap h1x
    (DagSort.nondeg_selectExpr _ _ _ _ _) (by rw [fanout_selectExpr]; omega)
    (fun _ _ _ _ h => (DagSort.strictMono_selectExpr (by omega)).injective h)
  have hN2 := preNodeOk_wire_inj hD hB hK members outSteps cap h2x
    (DagSort.nondeg_selectExpr _ _ _ _ _) (by rw [fanout_selectExpr]; omega)
    (fun _ _ _ _ h => (DagSort.strictMono_selectExpr (by omega)).injective h)
  have hN3 := preNodeOk_comp_one hD hB hK h3x hL hN1 (by omega)
  have hN4 := preNodeOk_comp_one hD hB hK h4x hR hN2 (by omega)
  have hNSlc := noSubst_comp hD h3x hNSl (noSubst_wire hD h1x)
  have hNSrc := noSubst_comp hD h4x hNSr (noSubst_wire hD h2x)
  have hdisjPre (wire : ℕ) (_ : wire < (a + b) * 2 + (n + n) * r) :=
    DagSort.preimages_selectExpr_eq_nil_or a b n r wire
  have hN5 : PreNodeOk members D K outSteps cap _ (max osL osR + 5) 1 (max psL psR + 10) :=
    ⟨by
      rw [dagOutSteps_of_getElem? hD h5x]
      simp only [dagOutStepsStep]
      have := hN3.outS
      have := hN4.outS
      omega,
    (Dag.outPreBound_append_wireComp_disj hD hB hK h5x h3x h4x h1x h2x
      (hN3.outPreBound hNSlc) (hN4.outPreBound hNSrc) hdisjPre).length_le,
    (preExecBound_append_wireComp_disj hD hB hK h5x h3x h4x h1x h2x hdisjPre hN3.exec
      hN4.exec).mono (by omega)⟩
  have hN6 := preNodeOk_idE hD hB hK members outSteps cap h6x (by omega)
  have hN7 := preNodeOk_comp_one hD hB hK h7x hN6 hN5 (by omega)
  refine ⟨?_, noSubst_comp hD h7x (noSubst_wire hD h6x) (noSubst_append hD h5x hNSlc hNSrc),
    hN7.mono (by omega) le_rfl (by omega)⟩
  refine ((((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_).push_self hN6 ?_ ?_).push_self hN7 ?_ ?_ <;> omega

-- A reversed chain adds seven to the sum of the descent budgets of its parts and eleven to the sum
-- of their machine budgets.
private theorem buildUnchain_preNodeOk {a b n r fst snd osF osS psF psS : ℕ}
    {st : DagState WireExpr SubstExpr F}
    (hcap : 2 ≤ cap) (hOS : osF + osS + 7 ≤ outSteps) (hPS : psF + psS + 11 ≤ preSteps)
    (hIn : (st.buildUnchain a b n r fst snd).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps)
    (hNSf : D.noSubst.getD fst false = true) (hNSs : D.noSubst.getD snd false = true)
    (hF : PreNodeOk members D K outSteps cap fst osF 1 psF)
    (hS : PreNodeOk members D K outSteps cap snd osS 1 psS) :
    AllPreNodesOk members D K (st.buildUnchain a b n r fst snd).1.nodes.length outSteps cap
        preSteps ∧
      D.noSubst.getD (st.buildUnchain a b n r fst snd).2 false = true ∧
      PreNodeOk members D K outSteps cap (st.buildUnchain a b n r fst snd).2
        (osF + osS + 7) 1 (psF + psS + 11) := by
  dsimp only [DagState.buildUnchain] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hN1 := preNodeOk_idE hD hB hK members outSteps cap h1x (by omega)
  have hN2 := preNodeOk_wire_inj hD hB hK members outSteps cap h2x
    (DagSort.nondeg_selectExpr _ _ _ _ _) (by rw [fanout_selectExpr]; omega)
    (fun _ _ _ _ h => (DagSort.strictMono_selectExpr le_rfl).injective h)
  have hN3 := preNodeOk_comp_one hD hB hK h3x hS hN2 (by omega)
  have hNSw := noSubst_wire hD h1x
  have hNSsc := noSubst_comp hD h3x hNSs (noSubst_wire hD h2x)
  have hLen := (Dag.outPreBound_append_disj hD hB hK h4x (hN1.outPreBound hNSw)
    (hN3.outPreBound hNSsc) (Dag.code_unchain_disj hD h1x h2x h3x)).length_le
  have hN4 : PreNodeOk members D K outSteps cap _ (osS + 5) 1 (psS + 8) :=
    ⟨by
      rw [dagOutSteps_of_getElem? hD h4x]
      simp only [dagOutStepsStep]
      have := hN1.outS
      have := hN3.outS
      omega,
    fun f w os h₁ h₂ h₃ => (hLen f w os h₁ h₂ h₃).trans (by simp),
    (preExecBound_append hD hB hK h4x hN1.exec hN3.exec
      fun f w os h₁ h₂ _ h₃ => (hLen f w os h₁ h₂ h₃).trans (by omega)).mono (by omega)⟩
  have hN5 := preNodeOk_comp_one hD hB hK h5x hF hN4 (by omega)
  refine ⟨?_, noSubst_comp hD h5x hNSf (noSubst_append hD h4x hNSw hNSsc),
    hN5.mono (by omega) le_rfl (by omega)⟩
  refine ((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_ <;> omega

-- The induction behind `buildUnsort_preNodeOk`, over the reversed merge and sort roots.
private theorem buildUnsortAux_preNodeOk {r sw : ℕ} (hcap : 6 * r + 6 ≤ cap)
    (hNSsw : D.noSubst.getD sw false = true) (hAGsw : D.allGates.getD sw false = true)
    (hSw : PreNodeOk members D K outSteps cap sw 1 1 1) :
    ∀ d (st : DagState WireExpr SubstExpr F),
      12 * d * d + 28 * d + 1 ≤ outSteps → (33 * d * d + 85 * d) / 2 + 1 ≤ preSteps →
      (DagState.buildUnsortAux r sw d st).1.InDag D →
      AllPreNodesOk members D K st.nodes.length outSteps cap preSteps →
      let res := DagState.buildUnsortAux r sw d st
      AllPreNodesOk members D K res.1.nodes.length outSteps cap preSteps ∧
        D.noSubst.getD res.2.1 false = true ∧ D.noSubst.getD res.2.2 false = true ∧
        PreNodeOk members D K outSteps cap res.2.1 (24 * d + 1) 1 (33 * d + 1) ∧
        PreNodeOk members D K outSteps cap res.2.2 (12 * d * d + 28 * d + 1) 1
          ((33 * d * d + 85 * d) / 2 + 1)
  | 0, st, hOS, hPS, hIn, hAll => by
    peel_pushes hIn => [h1x]
    have hN1 := preNodeOk_idE hD hB hK members outSteps cap h1x (by omega)
    exact ⟨hAll.push_self hN1 (by omega) (by omega), noSubst_wire hD h1x, noSubst_wire hD h1x,
      hN1, hN1⟩
  | d + 1, st, hOS, hPS, hIn, hAll => by
    dsimp only [DagState.buildUnsortAux] at hIn ⊢
    have hIn4 := ((PureBuilder.buildUnchain ..).extends _).inDag hIn
    have hIn3 := ((PureBuilder.buildUnhalves ..).extends _).inDag hIn4
    have hIn2 := ((PureBuilder.buildUnchain ..).extends _).inDag hIn3
    have hIn1 := ((PureBuilder.buildUnhalves ..).extends _).inDag hIn2
    have hIn0 := ((PureBuilder.buildUnlayer ..).extends _).inDag hIn1
    have hsq : 12 * (d + 1) * (d + 1) = 12 * d * d + 24 * d + 12 := by ring
    have hsq' : 33 * (d + 1) * (d + 1) = 33 * d * d + 66 * d + 33 := by ring
    obtain ⟨hA0, hNSum, hNSus, hNum, hNus⟩ := buildUnsortAux_preNodeOk hcap hNSsw hAGsw hSw d
      st (by omega) (by omega) hIn0 hAll
    obtain ⟨hA1, hNSul, hNul⟩ := buildUnlayer_preNodeOk hD hB hK hcap (by omega) (by omega)
      hIn1 hA0 hNSsw hAGsw hSw
    obtain ⟨hA2, hNSuhm, hNuhm⟩ := buildUnhalves_preNodeOk hD hB hK (by omega) (by omega)
      (by omega) hIn2 hA1 hNSum hNSum hNum hNum
    obtain ⟨hA3, hNSum', hNum'⟩ := buildUnchain_preNodeOk hD hB hK (by omega) (by omega)
      (by omega) hIn3 hA2 hNSul hNSuhm hNul hNuhm
    obtain ⟨hA4, hNSuhs, hNuhs⟩ := buildUnhalves_preNodeOk hD hB hK (by omega) (by omega)
      (by omega) hIn4 hA3 hNSus hNSus hNus hNus
    obtain ⟨hA5, hNSus', hNus'⟩ := buildUnchain_preNodeOk hD hB hK (by omega) (by omega)
      (by omega) hIn hA4 hNSuhs hNSum' hNuhs hNum'
    exact ⟨hA5, hNSum', hNSus', hNum'.mono (by omega) le_rfl (by omega),
      hNus'.mono (by omega) le_rfl (by omega)⟩

/-- **The reversed traced sorter.** Let `D` and `K` be as in `buildSortTrace_preNodeOk`, and let
every node of the state `st` meet the global budgets `outSteps` and `preSteps`. If the state after
`DagState.buildUnsort` for records of width `width` and depth `d` sits in `D`,
`6 * width + 6 ≤ cap`, and the global budgets are at least `12 * d * d + 28 * d + 1` and
`(33 * d * d + 85 * d) / 2 + 1`, every appended node meets them, and the reversed sorter has these
budgets and answers of at most one output. -/
theorem buildUnsort_preNodeOk {width d : ℕ} {st : DagState WireExpr SubstExpr F}
    (hcap : 6 * width + 6 ≤ cap)
    (hOS : 12 * d * d + 28 * d + 1 ≤ outSteps) (hPS : (33 * d * d + 85 * d) / 2 + 1 ≤ preSteps)
    (hIn : (st.buildUnsort width d).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildUnsort width d).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildUnsort width d).2
        (12 * d * d + 28 * d + 1) 1 ((33 * d * d + 85 * d) / 2 + 1) := by
  dsimp only [DagState.buildUnsort] at hIn ⊢
  have hIn1 : (st.push _).1.InDag D := ((PureBuilder.buildUnsortAux width _ d).extends _).inDag hIn
  peel_pushes hIn1 => [h1x]
  have hN1 := preNodeOk_leaf_nodup hD hB hK members outSteps cap h1x
    (compareSwapCircuit.nodup_switch_code_snd width) (by omega)
  obtain ⟨hA2, -, -, -, hNus⟩ := buildUnsortAux_preNodeOk hD hB hK hcap (noSubst_leaf hD h1x)
    (Dag.allGates_leaf hD h1x (compareSwapCircuit.le_of_mem_switch_code_snd width)) hN1 d _ hOS
    hPS hIn (hAll.push_self hN1 (by omega) (by omega))
  exact ⟨hA2, hNus⟩

end SortBuilders

end Cslib.Circuits.Boolean
