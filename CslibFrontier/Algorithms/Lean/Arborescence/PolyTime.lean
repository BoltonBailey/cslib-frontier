/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Arborescence.Branching
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.ArgMin
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-time Chu–Liu/Edmonds arborescence and branching solvers (`P`)

This file implements plain `ComputableInPolyTime` list-table versions of the Chu–Liu/Edmonds
minimum-cost rooted arborescence algorithm and Edmonds's Theorem 1 maximum-weight branching solver
[Edmonds1967Branchings], proving that the corresponding decision problems lie in `P` with binary
integer arc weights (`encIntBin`).

Contraction modifies arc costs solely via `otherCycleCost` additions (no integer subtraction), so
after `i` contraction rounds every intermediate table entry satisfies
`|cᵢ[u, w]| ≤ (n + 1) ^ i · M₀` and has binary bit length `O(L²)` in the input length `L`, keeping
the contraction stack and all reachable `ContractState`s bounded by a polynomial in `L`.

## Main definitions

* `Cslib.Algorithms.Lean.Arborescence.ArborescenceInstance`, `.ArborescenceDecInstance`,
  `.BranchingInstance`, `.BranchingDecInstance`: structured inputs and decision instances encoded
  with `enc_structure`.
* `Cslib.Algorithms.Lean.Arborescence.ContractLevel`, `.ContractState`: structured contraction
  frames and forward-pass state for `iterateWith` and `foldl_inv`.
* `Cslib.Algorithms.Lean.Arborescence.edmondsList`, `.edmondsOutList`, `.optimumBranchingList`:
  list-table solvers for minimum-cost spanning in-arborescences, out-arborescences, and
  maximum-weight branchings.
* `Cslib.Algorithms.Lean.Arborescence.minArborescenceDec`, `.minOutArborescenceDec`,
  `.maxBranchingDec`: decision languages for bounded-cost spanning in/out-arborescences and
  bounded-weight branchings.

## Main results

* `Cslib.Algorithms.Lean.Arborescence.computableInPolyTime_edmondsList`,
  `.computableInPolyTime_edmondsOutList`, `.computableInPolyTime_optimumBranchingList`:
  all three solvers are `ComputableInPolyTime` on binary integer weights.
* `Cslib.Algorithms.Lean.Arborescence.minArborescenceDec_mem_P`,
  `.minOutArborescenceDec_mem_P`, `.maxBranchingDec_mem_P`: all three decision problems belong to
  `Cslib.Complexity.P`.

## References

* [J. Edmonds, *Optimum branchings*][Edmonds1967Branchings], Sections 1–4 (Theorem 1)
-/

public section

namespace Cslib.Algorithms.Lean.Arborescence

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Problem instances and contraction state structures -/

/-- Row-major Boolean adjacency matrix encoding. -/
abbrev encAdjTable : List (List Bool) ↪ List Bool :=
  encList (encList encBool)

/-- Row-major binary integer weight or cost matrix encoding. -/
abbrev encIntTable : List (List ℤ) ↪ List Bool :=
  encList (encList encIntBin)

/-- Encoding of an optional list of unary vertex indices (`Option (List ℕ)`). -/
abbrev encParentOption : Option (List ℕ) ↪ List Bool :=
  encSilentOption (encList encUnary)

/-- Instance of the minimum-cost spanning arborescence problem on vertices `0, …, n - 1` (`n =
adj.length`), given by a Boolean adjacency table, a binary integer cost table, and a binary root
vertex index. -/
structure ArborescenceInstance where
  /-- `n × n` Boolean adjacency matrix (`adj[u][v] = true` for arc `u → v`). -/
  adj : List (List Bool)
  /-- `n × n` binary integer arc-cost matrix. -/
  cost : List (List ℤ)
  /-- Designated root vertex index (`root < adj.length`). -/
  root : ℕ

/-- Encoding of `ArborescenceInstance` with Boolean adjacency table, `encIntBin` cost matrix, and
binary root index `encNat`. -/
enc_structure encArborescenceInstance : ArborescenceInstance where
  adj : encAdjTable, cost : encIntTable, root : encNat

/-- Decision instance for minimum-cost spanning arborescence (`arcCost ≤ threshold`). -/
structure ArborescenceDecInstance where
  /-- Underlying weighted digraph and root instance. -/
  inst : ArborescenceInstance
  /-- Binary integer cost upper bound. -/
  threshold : ℤ

/-- Encoding of `ArborescenceDecInstance` as instance plus binary `encIntBin` threshold. -/
enc_structure encArborescenceDecInstance : ArborescenceDecInstance where
  inst : encArborescenceInstance, threshold : encIntBin

/-- Instance of the maximum-weight branching problem on vertices `0, …, n - 1`. -/
structure BranchingInstance where
  /-- `n × n` Boolean adjacency matrix. -/
  adj : List (List Bool)
  /-- `n × n` binary integer arc-weight matrix. -/
  weight : List (List ℤ)

/-- Encoding of `BranchingInstance` with Boolean adjacency table and `encIntBin` weights. -/
enc_structure encBranchingInstance : BranchingInstance where
  adj : encAdjTable, weight : encIntTable

/-- Decision instance for maximum-weight branching (`threshold ≤ arcCost`). -/
structure BranchingDecInstance where
  /-- Underlying weighted digraph instance. -/
  inst : BranchingInstance
  /-- Binary integer weight lower bound. -/
  threshold : ℤ

/-- Encoding of `BranchingDecInstance` as instance plus binary `encIntBin` threshold. -/
enc_structure encBranchingDecInstance : BranchingDecInstance where
  inst : encBranchingInstance, threshold : encIntBin

/-- One contraction level recorded by the forward pass of `edmondsTableAuxList` for bottom-up
expansion of parent pointers. -/
structure ContractLevel where
  /-- Selected parent table `f[v]` before contraction (`v < n`). -/
  parent : List ℕ
  /-- Cycle indicator mask `inCycle[v]` for the contracted directed cycle `C`. -/
  inCycle : List Bool
  /-- Best incoming vertex index into `C` from each `u ∉ C`, if any. -/
  bestEntry : List (Option ℕ)
  /-- Best outgoing vertex `x ∈ C` to each `w ∉ C`, if any. -/
  bestExit : List (Option ℕ)
  /-- Representative vertex `x₀ ∈ C` of the contracted cycle. -/
  rep : ℕ

/-- Encoding of `ContractLevel` with unary vertex indices bounded by `n`. -/
enc_structure encContractLevel : ContractLevel where
  parent : (encList encUnary), inCycle : (encList encBool),
  bestEntry : (encList (encSilentOption encUnary)), bestExit : (encList (encSilentOption encUnary)),
  rep : encUnary

/-- Forward contraction state of the list-based Chu–Liu/Edmonds solver. -/
structure ContractState where
  /-- Current contracted adjacency matrix. -/
  adj : List (List Bool)
  /-- Current contracted integer cost matrix. -/
  cost : List (List ℤ)
  /-- Root vertex index (`encUnary` during table contraction). -/
  root : ℕ
  /-- Whether contraction has terminated (acyclic solution found or infeasible). -/
  done : Bool
  /-- Base acyclic parent map when terminated cleanly, or `none`. -/
  result : Option (List ℕ)
  /-- Contraction frames pushed innermost-first for backward `foldl` expansion. -/
  stack : List ContractLevel

/-- Encoding of `ContractState` for `iterateWith`. -/
enc_structure encContractState : ContractState where
  adj : encAdjTable, cost : encIntTable,
  root : encUnary, done : encBool, result : encParentOption,
  stack : (encList encContractLevel)

/-- Input bundle for parameterized `edmondsTableAuxList`. -/
structure TableAuxInput where
  /-- Iteration bound (fuel) in unary. -/
  fuel : ℕ
  /-- Root vertex index in unary. -/
  root : ℕ
  /-- Boolean adjacency table. -/
  adj : List (List Bool)
  /-- Integer arc-cost table. -/
  cost : List (List ℤ)

/-- Encoding of `TableAuxInput` with unary fuel and root and binary integer costs. -/
enc_structure encTableAuxInput : TableAuxInput where
  fuel : encUnary, root : encUnary, adj : encAdjTable,
  cost : encIntTable

/-- Intermediate workspace record for one contraction round (`contractFromParent`). -/
structure ContractWork where
  /-- Current contraction state before the step. -/
  state : ContractState
  /-- Selected parent table `f`. -/
  parent : List ℕ
  /-- Representative vertex `x₀` of the detected cycle. -/
  rep : ℕ
  /-- Cycle indicator mask `inCycle`. -/
  inCycle : List Bool
  /-- Other-cycle-cost sum vector `otherCycleCost`. -/
  other : List ℤ
  /-- Best entry vector `bestEntry`. -/
  bestEntry : List (Option ℕ)
  /-- Best exit vector `bestExit`. -/
  bestExit : List (Option ℕ)

/-- Encoding of `ContractWork` for assembling step certificates without nested pair projections. -/
enc_structure encContractWork : ContractWork where
  state : encContractState, parent : (encList encUnary), rep : encUnary,
  inCycle : (encList encBool), other : (encList encIntBin),
  bestEntry : (encList (encSilentOption encUnary)), bestExit : (encList (encSilentOption encUnary))

/-! ### Table semantics and decision problems -/

/-- Read entry `(u, w)` of a Boolean adjacency table, defaulting out-of-bounds to `false`. -/
@[expose] def adjAt (a : List (List Bool)) (u w : ℕ) : Bool :=
  (a.getD u []).getD w false

/-- Read `(u, w)` entry of an integer cost table, defaulting out-of-bounds entries to `0`. -/
@[expose] def costAt (c : List (List ℤ)) (u w : ℕ) : ℤ :=
  (c.getD u []).getD w 0

/-- Digraph on `Fin a.length` defined by `adjAt a`. -/
@[expose] def tableDigraph (a : List (List Bool)) : Digraph (Fin a.length) where
  Adj u w := adjAt a u.val w.val = true

instance instDecidableRelTableDigraphAdj (a : List (List Bool)) :
    DecidableRel (tableDigraph a).Adj :=
  fun u w => inferInstanceAs (Decidable (adjAt a u.val w.val = true))

/-- Integer arc-cost function on `Fin n` extracted from `costAt c`. -/
@[expose] def tableCost (c : List (List ℤ)) {n : ℕ} (u w : Fin n) : ℤ :=
  costAt c u.val w.val

/-- Decision language for minimum-cost spanning in-arborescence (`arcCost T ≤ threshold`). -/
@[expose] def minArborescenceDec : Set ArborescenceDecInstance :=
  {d | ∃ h : d.inst.root < d.inst.adj.length,
    ∃ T : Digraph (Fin d.inst.adj.length),
      T.IsInArborescence ⟨d.inst.root, h⟩ ∧ T ≤ tableDigraph d.inst.adj ∧
        let _ := Classical.decRel T.Adj
        arcCost T (tableCost d.inst.cost) ≤ d.threshold}

/-- Decision language for minimum-cost spanning out-arborescence (`arcCost T ≤ threshold`). -/
@[expose] def minOutArborescenceDec : Set ArborescenceDecInstance :=
  {d | ∃ h : d.inst.root < d.inst.adj.length,
    ∃ T : Digraph (Fin d.inst.adj.length),
      T.IsOutArborescence ⟨d.inst.root, h⟩ ∧ T ≤ tableDigraph d.inst.adj ∧
        let _ := Classical.decRel T.Adj
        arcCost T (tableCost d.inst.cost) ≤ d.threshold}

/-- Decision language for maximum-weight branching (`threshold ≤ arcCost B`). -/
@[expose] def maxBranchingDec : Set BranchingDecInstance :=
  {d | ∃ B : Digraph (Fin d.inst.adj.length),
    B.IsBranching ∧ B ≤ tableDigraph d.inst.adj ∧
      let _ := Classical.decRel B.Adj
      d.threshold ≤ arcCost B (tableCost d.inst.weight)}

/-! ### List-based Chu–Liu/Edmonds operations -/

/-- Single step in scanning `List.range n` for the first index satisfying `pred` with minimum
`key`. -/
@[expose] def argMinStep (pred : ℕ → Bool) (key : ℕ → ℤ) (acc : Option ℕ) (j : ℕ) :
    Option ℕ :=
  if pred j then
    acc.elim (some j) fun cur => if decide (key j < key cur) then some j else some cur
  else acc

/-- First index in `List.range n` satisfying `pred` with minimum `key`. -/
@[expose] def argMinRange (n : ℕ) (pred : ℕ → Bool) (key : ℕ → ℤ) : Option ℕ :=
  (List.range n).foldl (argMinStep pred key) none

/-- Select cheapest valid incoming parent for each `v ≠ r` (`some r` at `v = r`), returning `none`
when some `v ≠ r` has no valid candidate arc. -/
@[expose] def selectParentsList (a : List (List Bool)) (c : List (List ℤ)) (r : ℕ) :
    Option (List ℕ) :=
  let n := a.length
  let opts := (List.range n).map fun v =>
    if v == r then some r
    else argMinRange n (fun w => adjAt a v w && (w != v)) (fun w => costAt c v w)
  if opts.all Option.isSome then some (opts.map fun o => o.getD 0) else none

/-- Follow parent table `f` from `x`, defaulting out-of-bounds lookups to `0`. -/
@[expose] def followParent (f : List ℕ) (x : ℕ) : ℕ :=
  f.getD x 0

/-- Test whether `x` reaches itself within `n` steps of `followParent f` (in `1 .. n` steps). -/
@[expose] def hasCycleFromList (n : ℕ) (f : List ℕ) (x : ℕ) : Bool :=
  (List.range n).any fun k => (followParent f)^[k + 1] x == x

/-- Find the first vertex `x < n` with `x ≠ r` lying on a cycle of `followParent f`. -/
@[expose] def findCycleList (n r : ℕ) (f : List ℕ) : Option ℕ :=
  (List.range n).find? fun x => (x != r) && hasCycleFromList n f x

/-- Boolean mask of vertices `y < n` in the `n`-step orbit of `x0` under `followParent f`. -/
@[expose] def cycleMaskList (n : ℕ) (f : List ℕ) (x0 : ℕ) : List Bool :=
  (List.range n).map fun y =>
    (List.range n).any fun k => (followParent f)^[k] x0 == y

/-- Subtraction-free sum `∑ y ∈ C \ {x}, c[y, f[y]]` for `x ∈ C`, and `0` outside `C`. -/
@[expose] def otherCycleCostList (n : ℕ) (c : List (List ℤ)) (f : List ℕ)
    (inCycle : List Bool) : List ℤ :=
  (List.range n).map fun x =>
    if inCycle.getD x false then
      (((List.range n).filter fun y => inCycle.getD y false && (y != x)).map fun y =>
        costAt c y (f.getD y 0)).sum
    else 0

/-- Best cycle vertex `y ∈ C` maximizing cheapness of `u → y` for each `u < n`. -/
@[expose] def bestEntryList (n : ℕ) (a : List (List Bool)) (c : List (List ℤ))
    (inCycle : List Bool) : List (Option ℕ) :=
  (List.range n).map fun u =>
    argMinRange n (fun y => inCycle.getD y false && adjAt a u y) (fun y => costAt c u y)

/-- Best exit vertex `x ∈ C` minimizing `c[x, w] + otherCycleCost[x]` for each `w < n`. -/
@[expose] def bestExitList (n : ℕ) (a : List (List Bool)) (c : List (List ℤ))
    (inCycle : List Bool) (other : List ℤ) : List (Option ℕ) :=
  (List.range n).map fun w =>
    argMinRange n (fun x => inCycle.getD x false && adjAt a x w)
      (fun x => costAt c x w + other.getD x 0)

/-- Contracted `n × n` adjacency table. -/
@[expose] def contractAdjList (n : ℕ) (inCycle : List Bool) (a : List (List Bool))
    (bEntry bExit : List (Option ℕ)) (x0 r : ℕ) : List (List Bool) :=
  (List.range n).map fun u =>
    (List.range n).map fun w =>
      if inCycle.getD u false then
        if u == x0 then !(inCycle.getD w false) && (bExit.getD w none).isSome
        else w == r
      else
        if inCycle.getD w false then (w == x0) && (bEntry.getD u none).isSome
        else adjAt a u w

/-- Contracted `n × n` subtraction-free integer cost table. -/
@[expose] def contractCostList (n : ℕ) (inCycle : List Bool) (c : List (List ℤ))
    (other : List ℤ) (bEntry bExit : List (Option ℕ)) (x0 : ℕ) : List (List ℤ) :=
  (List.range n).map fun u =>
    (List.range n).map fun w =>
      if inCycle.getD u false then
        if u == x0 then
          (bExit.getD w none).elim (costAt c u w) fun x => costAt c x w + other.getD x 0
        else 0
      else
        if w == x0 then
          (bEntry.getD u none).elim (costAt c u w) fun y => costAt c u y
        else costAt c u w

/-- Expand a contracted parent list `q` using one saved `ContractLevel`. -/
@[expose] def expandLevelList (lvl : ContractLevel) (q : List ℕ) : List ℕ :=
  let n := lvl.inCycle.length
  let qx0 := q.getD lvl.rep 0
  let bx := lvl.bestExit.getD qx0 none
  (List.range n).map fun v =>
    if lvl.inCycle.getD v false then
      bx.elim (lvl.parent.getD v 0) fun x => if v == x then qx0 else lvl.parent.getD v 0
    else if q.getD v 0 == lvl.rep then (lvl.bestEntry.getD v none).getD v
    else q.getD v 0

/-- Perform one cycle-contraction step given selected parent table `f` and cycle witness `x0`. -/
@[expose] def contractFromParent (s : ContractState) (f : List ℕ) (x0 : ℕ) : ContractState :=
  let n := s.adj.length
  let inCycle := cycleMaskList n f x0
  let other := otherCycleCostList n s.cost f inCycle
  let bEntry := bestEntryList n s.adj s.cost inCycle
  let bExit := bestExitList n s.adj s.cost inCycle other
  let a' := contractAdjList n inCycle s.adj bEntry bExit x0 s.root
  let c' := contractCostList n inCycle s.cost other bEntry bExit x0
  let lvl : ContractLevel := ⟨f, inCycle, bEntry, bExit, x0⟩
  ⟨a', c', s.root, false, none, lvl :: s.stack⟩

/-- Perform one step of the iterative forward contraction pass. -/
@[expose] def contractStep (s : ContractState) : ContractState :=
  if s.done then s
  else
    (selectParentsList s.adj s.cost s.root).elim
      ⟨s.adj, s.cost, s.root, true, none, s.stack⟩
      fun f =>
        (findCycleList s.adj.length s.root f).elim
          ⟨s.adj, s.cost, s.root, true, some f, s.stack⟩
          fun x0 => contractFromParent s f x0

/-- Iterative list-table Chu–Liu/Edmonds solver running `fuel` forward steps followed by stack
expansion. -/
@[expose] def edmondsTableAuxList (fuel r : ℕ) (a : List (List Bool)) (c : List (List ℤ)) :
    Option (List ℕ) :=
  let init : ContractState := ⟨a, c, r, false, none, []⟩
  let final := contractStep^[fuel] init
  final.result.map fun base => final.stack.foldl (fun q lvl => expandLevelList lvl q) base

/-- Normalize `inst.root` to a unary-bounded index (`0` when out of bounds). -/
@[expose] def clampedRoot (inst : ArborescenceInstance) : ℕ :=
  if decide ((inst.root : ℤ) < (inst.adj.length : ℤ)) then inst.root else 0

/-- Solve minimum-cost spanning in-arborescence for `inst`, returning `none` if `root ≥ n` or no
spanning in-arborescence exists. -/
@[expose] def edmondsList (inst : ArborescenceInstance) : Option (List ℕ) :=
  if decide ((inst.root : ℤ) < (inst.adj.length : ℤ)) then
    edmondsTableAuxList inst.adj.length (clampedRoot inst) inst.adj inst.cost
  else none

/-- Transpose an `n × n` Boolean matrix (`n = a.length`). -/
@[expose] def transposeBoolTable (a : List (List Bool)) : List (List Bool) :=
  let n := a.length
  (List.range n).map fun u => (List.range n).map fun w => adjAt a w u

/-- Transpose an `n × n` integer matrix (`c[w, u]` for `u, w < n`). -/
@[expose] def transposeIntTable (n : ℕ) (c : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map fun u => (List.range n).map fun w => costAt c w u

/-- Solve minimum-cost spanning out-arborescence by reversing all arcs and costs. -/
@[expose] def edmondsOutList (inst : ArborescenceInstance) : Option (List ℕ) :=
  if decide ((inst.root : ℤ) < (inst.adj.length : ℤ)) then
    edmondsTableAuxList inst.adj.length (clampedRoot inst)
      (transposeBoolTable inst.adj) (transposeIntTable inst.adj.length inst.cost)
  else none

/-- Decision procedure for `minArborescenceDec`. -/
@[expose] def minArborescenceDecide (d : ArborescenceDecInstance) : Bool :=
  (edmondsList d.inst).elim false fun p =>
    let r := clampedRoot d.inst
    let n := d.inst.adj.length
    let total := (((List.range n).filter fun v => v != r).map fun v =>
      costAt d.inst.cost v (p.getD v 0)).sum
    decide (total ≤ d.threshold)

/-- Decision procedure for `minOutArborescenceDec`. -/
@[expose] def minOutArborescenceDecide (d : ArborescenceDecInstance) : Bool :=
  (edmondsOutList d.inst).elim false fun p =>
    let r := clampedRoot d.inst
    let n := d.inst.adj.length
    let total := (((List.range n).filter fun v => v != r).map fun v =>
      costAt d.inst.cost (p.getD v 0) v).sum
    decide (total ≤ d.threshold)

/-- `(n + 1) × (n + 1)` super-root adjacency matrix with reversed real arcs (`v < n, u < n`:
`adj[u, v]`) and fallback arcs `v → n` (`v < n`). -/
@[expose] def superRootAdjList (a : List (List Bool)) : List (List Bool) :=
  let n := a.length
  (List.range (n + 1)).map fun u =>
    (List.range (n + 1)).map fun w =>
      if u == n then false
      else if w == n then true
      else adjAt a w u

/-- `(n + 1) × (n + 1)` super-root cost matrix with negated reversed weights `-wt[w, u]` and `0`
on fallback arcs incident to vertex `n`. -/
@[expose] def superRootWeightList (n : ℕ) (wt : List (List ℤ)) : List (List ℤ) :=
  (List.range (n + 1)).map fun u =>
    (List.range (n + 1)).map fun w =>
      if u == n then 0
      else if w == n then 0
      else -costAt wt w u

/-- Optimum branching parent map on `0, …, n - 1` computed via Edmonds's super-root reduction
(`p[v] = v` denotes a root of a component tree). -/
@[expose] def optimumBranchingList (B : BranchingInstance) : List ℕ :=
  let n := B.adj.length
  let adj' := superRootAdjList B.adj
  let wt' := superRootWeightList n B.weight
  (edmondsTableAuxList (n + 1) n adj' wt').elim [] fun p =>
    (List.range n).map fun v =>
      let pv := p.getD v 0
      if pv == n then v else pv

/-- Decision procedure for `maxBranchingDec`. -/
@[expose] def maxBranchingDecide (d : BranchingDecInstance) : Bool :=
  let n := d.inst.adj.length
  let p := optimumBranchingList d.inst
  let total := (((List.range n).filter fun v => p.getD v 0 != v).map fun v =>
    costAt d.inst.weight (p.getD v 0) v).sum
  decide (d.threshold ≤ total)

/-! ### Polynomial-time certificates for list operations -/

private theorem argMinStep_lt {pred : ℕ → Bool} {key : ℕ → ℤ} {n j : ℕ} {acc : Option ℕ}
    (hj : j < n) (hacc : ∀ cur, acc = some cur → cur < n) :
    ∀ res, argMinStep pred key acc j = some res → res < n := by
  intro res hres
  cases acc <;> simp only [argMinStep, Option.elim_none, Option.elim_some] at hres <;>
    split_ifs at hres <;> simp only [Option.some.injEq] at hres
  exacts [hres ▸ hj, hres ▸ hj, hres ▸ hacc _ rfl, hres ▸ hacc _ rfl]

private theorem foldl_argMinStep_lt (pred : ℕ → Bool) (key : ℕ → ℤ) (n : ℕ)
    (l : List ℕ) (hl : ∀ j ∈ l, j < n) (acc : Option ℕ) (hacc : ∀ cur, acc = some cur → cur < n) :
    ∀ res, l.foldl (argMinStep pred key) acc = some res → res < n :=
  l.foldlRecOn (motive := fun a => ∀ res, a = some res → res < n) _ hacc
    fun _ ih j hj => argMinStep_lt (hl j hj) ih

private theorem computableInPolyTime_argMinRange {γ π : Type}
    {encIn : γ ↪ List Bool} {encPar : π ↪ List Bool}
    {par : γ → π} {bound : γ → ℕ} {pred : π → ℕ → Bool} {key : π → ℕ → ℤ}
    (hpar : ComputableInPolyTime par encIn encPar)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hpred : ComputableInPolyTime (fun p : π × ℕ => pred p.1 p.2)
      (encProd encPar encUnary) encBool)
    (hkey : ComputableInPolyTime (fun p : π × ℕ => key p.1 p.2)
      (encProd encPar encUnary) encIntBin) :
    ComputableInPolyTime (fun x => argMinRange (bound x) (pred (par x)) (key (par x)))
      encIn (encSilentOption encUnary) :=
  foldlWith_inv (encA := encUnary) (encB := encSilentOption encUnary)
    (encL := encList encUnary) (encP := encPar)
    (par := par) (list := fun x => List.range (bound x)) (init := fun _ => none)
    (step := fun p acc j => argMinStep (pred p) (key p) acc j)
    hpar (by fun_prop) (const none) (by polytime [argMinStep])
    (fun x acc => ∀ res, acc = some res → res < bound x)
    (fun _ _ h => by simp at h)
    (fun _ _ _ hj hacc => argMinStep_lt (List.mem_range.mp hj) hacc)
    (size := fun x => bound x + 1) (by growth_poly)
    fun x acc hacc => length_encOption_le encUnary fun res hres => by
      simpa only [encUnary_apply, List.length_replicate] using (hacc res hres).le

private theorem computableInPolyTime_adjAt' {γ : Type} {encIn : γ ↪ List Bool}
    {a : γ → List (List Bool)} {u w : γ → ℕ}
    (ha : ComputableInPolyTime a encIn (encList (encList encBool)))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => adjAt (a x) (u x) (w x)) encIn encBool :=
  listGetDWithInput (listGetDWithInput ha hu []) hw false

private theorem computableInPolyTime_costAt' {γ : Type} {encIn : γ ↪ List Bool}
    {c : γ → List (List ℤ)} {u w : γ → ℕ}
    (hc : ComputableInPolyTime c encIn (encList (encList encIntBin)))
    (hu : ComputableInPolyTime u encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => costAt (c x) (u x) (w x)) encIn encIntBin :=
  listGetDWithInput (listGetDWithInput hc hu []) hw 0

attribute [local fun_prop] computableInPolyTime_adjAt' computableInPolyTime_costAt'

private theorem computableInPolyTime_selectParentsState :
    ComputableInPolyTime
      (fun s : ContractState => selectParentsList s.adj s.cost s.root)
      encContractState (encSilentOption (encList encUnary)) := by
  have harg : ComputableInPolyTime
      (fun q : ContractState × ℕ =>
        argMinRange q.1.adj.length (fun w => adjAt q.1.adj q.2 w && (w != q.2))
          (fun w => costAt q.1.cost q.2 w))
      (encProd encContractState encUnary) (encSilentOption encUnary) :=
    computableInPolyTime_argMinRange (encPar := encProd encContractState encUnary)
      (par := fun q => q) (by polytime) (by polytime) (by polytime) (by polytime)
  polytime [selectParentsList]

private theorem followParent_iterate_le (f : List ℕ) (x : ℕ) :
    ∀ k, (followParent f)^[k] x ≤ max x (encList encUnary f).length
  | 0 => le_max_left _ _
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (List.getD_le_of_forall_le (fun y hy => by
      have h : (encUnary y).length ≤ (encList encUnary f).length :=
        SizedListEncoding.length_elem_le f y hy
      simpa only [encUnary_apply, List.length_replicate] using h) _).trans (le_max_right _ _)

@[local fun_prop]
private theorem computableInPolyTime_followParent_iterate {γ : Type} {enc : γ ↪ List Bool}
    {f : γ → List ℕ} {x k : γ → ℕ}
    (hf : ComputableInPolyTime f enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun p => (followParent (f p))^[k p] (x p)) enc encUnary :=
  ComputableInPolyTime.iterateWith hf hk hx (listGetDWithInput (fst _ _) (snd _ _) 0)
    (bound := fun p => max (x p) (encList encUnary (f p)).length) (by growth_poly)
    fun p i _ => by
      simpa only [encUnary_apply, List.length_replicate] using followParent_iterate_le (f p) (x p) i

@[local fun_prop]
private theorem computableInPolyTime_hasCycleFromList {γ : Type} {enc : γ ↪ List Bool}
    {n x : γ → ℕ} {f : γ → List ℕ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun p => hasCycleFromList (n p) (f p) (x p)) enc encBool := by
  polytime [hasCycleFromList, followParent]

private theorem computableInPolyTime_findCycleList :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => findCycleList p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encUnary) (encList encUnary)) (encSilentOption encUnary) := by
  polytime [findCycleList]

@[local fun_prop]
private theorem computableInPolyTime_cycleMaskWork :
    ComputableInPolyTime
      (fun w : ContractWork => cycleMaskList w.state.adj.length w.parent w.rep)
      encContractWork (encList encBool) := by
  polytime [cycleMaskList]

@[local fun_prop]
private theorem computableInPolyTime_otherCycleCostWork :
    ComputableInPolyTime
      (fun w : ContractWork =>
        otherCycleCostList w.state.adj.length w.state.cost w.parent w.inCycle)
      encContractWork (encList encIntBin) := by
  polytime [otherCycleCostList]

@[local fun_prop]
private theorem computableInPolyTime_bestEntryWork :
    ComputableInPolyTime
      (fun w : ContractWork =>
        bestEntryList w.state.adj.length w.state.adj w.state.cost w.inCycle)
      encContractWork (encList (encSilentOption encUnary)) :=
  mapWithInput (by polytime)
    (computableInPolyTime_argMinRange (encPar := encProd encContractWork encUnary)
      (par := fun q => q) (by polytime) (by polytime) (by polytime) (by polytime))

@[local fun_prop]
private theorem computableInPolyTime_bestExitWork :
    ComputableInPolyTime
      (fun w : ContractWork =>
        bestExitList w.state.adj.length w.state.adj w.state.cost w.inCycle w.other)
      encContractWork (encList (encSilentOption encUnary)) :=
  mapWithInput (by polytime)
    (computableInPolyTime_argMinRange (encPar := encProd encContractWork encUnary)
      (par := fun q => q) (by polytime) (by polytime) (by polytime) (by polytime))

@[local fun_prop]
private theorem computableInPolyTime_contractAdjWork :
    ComputableInPolyTime
      (fun w : ContractWork =>
        contractAdjList w.state.adj.length w.inCycle w.state.adj w.bestEntry w.bestExit
          w.rep w.state.root)
      encContractWork (encList (encList encBool)) := by
  polytime [contractAdjList]

@[local fun_prop]
private theorem computableInPolyTime_contractCostWork :
    ComputableInPolyTime
      (fun w : ContractWork =>
        contractCostList w.state.adj.length w.inCycle w.state.cost w.other w.bestEntry
          w.bestExit w.rep)
      encContractWork (encList (encList encIntBin)) := by
  polytime [contractCostList]

private theorem computableInPolyTime_contractFromParent :
    ComputableInPolyTime
      (fun p : (ContractState × List ℕ) × ℕ => contractFromParent p.1.1 p.1.2 p.2)
      (encProd (encProd encContractState (encList encUnary)) encUnary) encContractState := by
  have hc {α : Type} {enc : α ↪ List Bool} {f : ContractWork → ContractWork} {g : α → ContractWork}
      (hf : ComputableInPolyTime f encContractWork encContractWork)
      (hg : ComputableInPolyTime g enc encContractWork) := hf.comp hg
  simpa only [Function.comp_def, contractFromParent] using
    ComputableInPolyTime.comp (encMid := encContractWork)
      (by polytime : ComputableInPolyTime (fun w : ContractWork => ContractState.mk
        (contractAdjList w.state.adj.length w.inCycle w.state.adj
          w.bestEntry w.bestExit w.rep w.state.root)
        (contractCostList w.state.adj.length w.inCycle w.state.cost
          w.other w.bestEntry w.bestExit w.rep)
        w.state.root false none
        (⟨w.parent, w.inCycle, w.bestEntry, w.bestExit, w.rep⟩ :: w.state.stack))
        encContractWork encContractState)
      (hc (f := fun w => { w with
        bestExit := bestExitList w.state.adj.length w.state.adj w.state.cost w.inCycle w.other })
        (by polytime)
      (hc (f := fun w => { w with
        bestEntry := bestEntryList w.state.adj.length w.state.adj w.state.cost w.inCycle })
        (by polytime)
      (hc (f := fun w => { w with
        other := otherCycleCostList w.state.adj.length w.state.cost w.parent w.inCycle })
        (by polytime)
      (hc (f := fun w => { w with
        inCycle := cycleMaskList w.state.adj.length w.parent w.rep }) (by polytime)
        (by polytime : ComputableInPolyTime (fun p : (ContractState × List ℕ) × ℕ =>
          ContractWork.mk p.1.1 p.1.2 p.2 [] [] [] [])
          (encProd (encProd encContractState (encList encUnary)) encUnary) encContractWork)))))

private theorem computableInPolyTime_contractStep :
    ComputableInPolyTime contractStep encContractState encContractState :=
  ite (by fun_prop) id' <|
    optionElimWithInput computableInPolyTime_selectParentsState (by fun_prop) <|
      optionElimWithInput
        (computableInPolyTime_findCycleList.comp (by fun_prop :
          ComputableInPolyTime (fun q : ContractState × List ℕ => ((q.1.adj.length, q.1.root), q.2))
            _ _))
        (by fun_prop) computableInPolyTime_contractFromParent

private theorem computableInPolyTime_expandLevelList :
    ComputableInPolyTime (fun p : List ℕ × ContractLevel => expandLevelList p.2 p.1)
      (encProd (encList encUnary) encContractLevel) (encList encUnary) :=
  mapWithInput (range.comp (by fun_prop)) <|
    ite (by fun_prop)
      (optionElimWithInput (by fun_prop) (by fun_prop)
        (ite (by fun_prop) (by fun_prop) (by fun_prop)))
      (ite (by fun_prop) (optionGetDWithInput (by fun_prop) (by fun_prop)) (by fun_prop))

/-! ### Bit-length invariant and polynomial-time certificate for `edmondsTableAuxList` -/

private theorem costAt_natAbs_le {c : List (List ℤ)} {M : ℕ}
    (hc : ∀ row ∈ c, ∀ z ∈ row, z.natAbs ≤ M) (u w : ℕ) : (costAt c u w).natAbs ≤ M := by
  rcases List.getD_mem_or c u [] with hrow | hrow
  · exact (List.getD_mem_or (c.getD u []) w 0).elim (hc _ hrow _)
      fun hz => by simp only [costAt, hz, Int.natAbs_zero, Nat.zero_le]
  · simp only [costAt, hrow, List.getD_nil, Int.natAbs_zero, Nat.zero_le]

private theorem list_sum_natAbs_le {M : ℕ} :
    ∀ l : List ℤ, (∀ z ∈ l, z.natAbs ≤ M) → l.sum.natAbs ≤ l.length * M
  | [], _ => Nat.zero_le _
  | a :: l, h => by
    have := h a List.mem_cons_self
    have := list_sum_natAbs_le l fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem otherCycleCostList_natAbs_le {n : ℕ} {c : List (List ℤ)} {f : List ℕ}
    {inCycle : List Bool} {M : ℕ} (hc : ∀ row ∈ c, ∀ z ∈ row, z.natAbs ≤ M) (x : ℕ) :
    ((otherCycleCostList n c f inCycle).getD x 0).natAbs ≤ n * M := by
  by_cases hx : x < n
  · rw [otherCycleCostList, List.getD_map_range _ _ hx]
    split_ifs
    · refine (list_sum_natAbs_le _ fun v hv =>
        (List.mem_map.mp hv).elim fun z h => h.2 ▸ costAt_natAbs_le hc z _).trans ?_
      simpa using Nat.mul_le_mul_right M ((List.length_filter_le _ _).trans_eq List.length_range)
    · exact Nat.zero_le _
  · rw [List.getD_eq_default _ _ (by simpa [otherCycleCostList] using Nat.le_of_not_lt hx)]
    exact Nat.zero_le _

private theorem contractCostList_natAbs_le {n : ℕ} {inCycle : List Bool} {c : List (List ℤ)}
    {other : List ℤ} {bEntry bExit : List (Option ℕ)} {x0 M : ℕ}
    (hc : ∀ row ∈ c, ∀ z ∈ row, z.natAbs ≤ M) (ho : ∀ x, (other.getD x 0).natAbs ≤ n * M) :
    ∀ row ∈ contractCostList n inCycle c other bEntry bExit x0,
      ∀ z ∈ row, z.natAbs ≤ (n + 1) * M := by
  have hbase (u w : ℕ) : (costAt c u w).natAbs ≤ (n + 1) * M :=
    (costAt_natAbs_le hc u w).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n))
  intro row hrow z hz
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hz
  split_ifs
  · cases bExit.getD w none with
    | none => exact hbase u w
    | some x =>
      exact (Int.natAbs_add_le _ _).trans (by
        simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add (costAt_natAbs_le hc x w) (ho x))
  · exact Nat.zero_le _
  · cases bEntry.getD u none <;> exact hbase u _
  · exact hbase u w

private theorem encListBool_table_le (a : List (List Bool)) (n : ℕ)
    (h1 : a.length ≤ n) (h2 : ∀ r ∈ a, r.length ≤ n) :
    (encList (encList encBool) a).length ≤ n * (6 * n + 1) :=
  (length_encList_le_mul (encList encBool) h1 (b := 3 * n) fun r hr =>
    (length_encList_le_mul encBool (h2 r hr) (b := 1) fun _ _ => by simp [encBool_apply]).trans
      (by omega)).trans (by nlinarith)

private structure StateBoundInv (x : TableAuxInput) (M₀ i : ℕ) (s : ContractState) : Prop where
  adj_len : s.adj.length = x.adj.length
  root_eq : s.root = x.root
  adj_code : (encList (encList encBool) s.adj).length ≤
    (encList (encList encBool) x.adj).length + x.adj.length * (6 * x.adj.length + 1)
  cost_abs : ∀ row ∈ s.cost, ∀ z ∈ row, z.natAbs ≤ (x.adj.length + 1) ^ i * M₀
  cost_rows : s.cost = x.cost ∨
    (s.cost.length = x.adj.length ∧ ∀ row ∈ s.cost, row.length = x.adj.length)
  result_bound : ∀ f, s.result = some f →
    f.length ≤ x.adj.length ∧ ∀ v ∈ f, v ≤ max x.root x.adj.length
  stack_len : s.stack.length ≤ i
  stack_bound : ∀ lvl ∈ s.stack,
    lvl.parent.length ≤ x.adj.length ∧ (∀ v ∈ lvl.parent, v ≤ max x.root x.adj.length) ∧
    lvl.inCycle.length ≤ x.adj.length ∧
    lvl.bestEntry.length ≤ x.adj.length ∧
    (∀ o ∈ lvl.bestEntry, ∀ v, o = some v → v ≤ x.adj.length) ∧
    lvl.bestExit.length ≤ x.adj.length ∧ (∀ o ∈ lvl.bestExit, ∀ v, o = some v → v ≤ x.adj.length) ∧
    lvl.rep ≤ x.adj.length

private theorem selectParentsList_bound (a : List (List Bool)) (c : List (List ℤ)) (r : ℕ)
    (f : List ℕ) (hf : selectParentsList a c r = some f) :
    f.length = a.length ∧ ∀ v ∈ f, v ≤ max r a.length := by
  unfold selectParentsList at hf
  dsimp only at hf
  split_ifs at hf
  obtain rfl := Option.some_injective _ hf
  refine ⟨by simp, fun v hv => ?_⟩
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨_, ⟨idx, -, rfl⟩, rfl⟩ := hv
  split_ifs
  · exact le_max_left _ _
  · cases harg : argMinRange a.length _ _ with
    | none => exact Nat.zero_le _
    | some w =>
      exact (Nat.le_of_lt (foldl_argMinStep_lt _ _ a.length (List.range a.length)
        (fun _ hj => List.mem_range.mp hj) none (fun _ h => nomatch h) w harg)).trans
        (le_max_right _ _)

/-- Shared bound for `bestEntryList` and `bestExitList`: a row of `n` arg-min lookups over
`List.range n` has length `n` and entries at most `n`. -/
private theorem argMinRangeList_bound (n : ℕ) {pred : ℕ → ℕ → Bool} {key : ℕ → ℕ → ℤ} :
    ((List.range n).map fun u => argMinRange n (pred u) (key u)).length = n ∧
      ∀ o ∈ (List.range n).map (fun u => argMinRange n (pred u) (key u)), ∀ v, o = some v →
        v ≤ n := by
  refine ⟨by simp, fun o ho v hv => ?_⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.mp ho
  exact Nat.le_of_lt (foldl_argMinStep_lt _ _ n (List.range n)
    (fun j hj => List.mem_range.mp hj) none (fun _ h => nomatch h) v hv)

private theorem stateBoundInv_step (x : TableAuxInput) (M₀ i : ℕ) {s : ContractState}
    (hs : StateBoundInv x M₀ i s) :
    StateBoundInv x M₀ (i + 1) (contractStep s) := by
  have hkeep {d res} (hres : ∀ f, res = some f →
      f.length ≤ x.adj.length ∧ ∀ v ∈ f, v ≤ max x.root x.adj.length) :
      StateBoundInv x M₀ (i + 1) ⟨s.adj, s.cost, s.root, d, res, s.stack⟩ :=
    ⟨hs.adj_len, hs.root_eq, hs.adj_code,
      fun row hr z hz => (hs.cost_abs row hr z hz).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ i))),
      hs.cost_rows, hres, hs.stack_len.trans (Nat.le_succ i), hs.stack_bound⟩
  unfold contractStep
  split_ifs
  · exact hkeep hs.result_bound
  · cases hsel : selectParentsList s.adj s.cost s.root with
    | none =>
      simp only [Option.elim_none]
      exact hkeep fun _ h => nomatch h
    | some f =>
      have hf := hs.adj_len ▸ hs.root_eq ▸ selectParentsList_bound s.adj s.cost s.root f hsel
      simp only [Option.elim_some]
      cases hcyc : findCycleList s.adj.length s.root f with
      | none =>
        simp only [Option.elim_none]
        exact hkeep fun g hg => Option.some_injective _ hg ▸ ⟨hf.1.le, hf.2⟩
      | some x0 =>
        have hn := hs.adj_len
        have hx0 : x0 ≤ x.adj.length :=
          Nat.le_of_lt (hn ▸ List.mem_range.mp (List.mem_of_find?_eq_some hcyc))
        simp only [Option.elim_some, contractFromParent, bestEntryList, bestExitList]
        refine ⟨by simp [contractAdjList, hn], hs.root_eq,
          (encListBool_table_le _ x.adj.length (by simp [contractAdjList, hn])
            (by simp [contractAdjList, hn])).trans (Nat.le_add_left _ _),
          fun row hrow z hz => by
            simpa [hn, pow_succ', Nat.mul_assoc] using contractCostList_natAbs_le
              hs.cost_abs (otherCycleCostList_natAbs_le hs.cost_abs) row hrow z hz,
          .inr ⟨by simp [contractCostList, hn], by simp [contractCostList, hn]⟩,
          (fun _ h => nomatch h), Nat.succ_le_succ hs.stack_len, fun lvl hlvl =>
            (List.mem_cons.mp hlvl).elim (fun h => h ▸ ⟨hf.1.le, hf.2, by simp [cycleMaskList, hn],
              (argMinRangeList_bound s.adj.length).1.le.trans_eq hn,
              fun o ho v hv => ((argMinRangeList_bound s.adj.length).2 o ho v hv).trans_eq hn,
              (argMinRangeList_bound s.adj.length).1.le.trans_eq hn,
              fun o ho v hv => ((argMinRangeList_bound s.adj.length).2 o ho v hv).trans_eq hn,
              hx0⟩) (hs.stack_bound lvl)⟩

private theorem stateBoundInv_iterate (x : TableAuxInput) :
    ∀ i, StateBoundInv x (2 ^ (encTableAuxInput x).length - 1) i
      (contractStep^[i] ⟨x.adj, x.cost, x.root, false, none, []⟩)
  | 0 => ⟨rfl, rfl, Nat.le_add_right _ _, fun row hr z hz => by
      have h1 : (encIntBin z).length ≤ (encList encIntBin row).length :=
        SizedListEncoding.length_elem_le row z hz
      have h2 : (encList encIntBin row).length ≤ (encTableAuxInput x).length :=
        (SizedListEncoding.length_elem_le x.cost row hr).trans (encTableAuxInput_cost_length_le x)
      rw [length_encIntBin] at h1
      have hlt : z.natAbs < 2 ^ (encTableAuxInput x).length := Nat.size_le.mp (by omega)
      simp only [pow_zero, Nat.one_mul]
      omega,
      .inl rfl, (fun _ h => nomatch h), le_rfl, (fun _ h => nomatch h)⟩
  | i + 1 => by
    rw [Function.iterate_succ_apply']
    exact stateBoundInv_step x _ i (stateBoundInv_iterate x i)

private def tableAuxStateBound (L : ℕ) : ℕ :=
  let sAdj := L + L * (6 * L + 1)
  let sCost := L + L * (2 * (L * (2 * (L * (L + 1) + 1 + L + 1) + 1)) + 1)
  let sRes := 1 + L * (2 * L + 1)
  let sLvl := 2 * (L * (2 * L + 1)) + 1 + (2 * (3 * L) + 1 +
    (2 * (L * (2 * (L + 1) + 1)) + 1 + (2 * (L * (2 * (L + 1) + 1)) + 1 + L)))
  let sStack := L * (2 * sLvl + 1)
  2 * sAdj + 1 + (2 * sCost + 1 + (2 * L + 1 + (2 * 1 + 1 + (2 * sRes + 1 + sStack))))

private theorem length_encContractState_le (x : TableAuxInput) {i : ℕ} (hi : i ≤ x.fuel) :
    (encContractState (contractStep^[i] ⟨x.adj, x.cost, x.root, false, none, []⟩)).length ≤
      tableAuxStateBound (encTableAuxInput x).length := by
  set L := (encTableAuxInput x).length
  have hfuel : x.fuel ≤ L := by
    simpa only [encUnary_apply, List.length_replicate] using encTableAuxInput_fuel_length_le x
  have hroot : x.root ≤ L := by
    simpa only [encUnary_apply, List.length_replicate] using encTableAuxInput_root_length_le x
  have hadj_in : (encList (encList encBool) x.adj).length ≤ L := encTableAuxInput_adj_length_le x
  have hn : x.adj.length ≤ L := (SizedListEncoding.length_le (encA := encList encBool)
    (encL := encList (encList encBool)) x.adj).trans hadj_in
  have hinv : StateBoundInv x (2 ^ L - 1) i _ := stateBoundInv_iterate x i
  set s := contractStep^[i] ⟨x.adj, x.cost, x.root, false, none, []⟩
  have hadj_code : (encList (encList encBool) s.adj).length ≤ L + L * (6 * L + 1) :=
    hinv.adj_code.trans (Nat.add_le_add hadj_in (Nat.mul_le_mul hn (by omega)))
  have hcost_code : (encList (encList encIntBin) s.cost).length ≤
      L + L * (2 * (L * (2 * (L * (L + 1) + 1 + L + 1) + 1)) + 1) :=
    hinv.cost_rows.elim
      (fun h => h ▸ (encTableAuxInput_cost_length_le x).trans (Nat.le_add_right _ _))
      fun ⟨hrows_len, hrows_each⟩ => (length_encList_le_mul (encList encIntBin) (hrows_len ▸ hn)
        (b := L * (2 * (L * (L + 1) + 1 + L + 1) + 1)) fun row hrow =>
          length_encList_le_mul encIntBin (hrows_each row hrow ▸ hn)
            (b := L * (L + 1) + 1 + L + 1) fun z hz => by
              rw [length_encIntBin]
              have := Nat.size_le_size (hinv.cost_abs row hrow z hz)
              have := Nat.size_mul_le ((x.adj.length + 1) ^ i) (2 ^ L - 1)
              have := Nat.size_pow_le (x.adj.length + 1) i
              have := Nat.size_le.mpr (Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos)
              have : i * (x.adj.length + 1).size ≤ L * (L + 1) :=
                Nat.mul_le_mul (hi.trans hfuel) ((Nat.size_le_self _).trans (by omega))
              omega).trans (Nat.le_add_left _ _)
  have hroot_code : s.root ≤ L := hinv.root_eq ▸ hroot
  have hres_code : (encSilentOption (encList encUnary) s.result).length ≤ 1 + L * (2 * L + 1) := by
    simpa only [Nat.add_comm] using length_encOption_le (encList encUnary) (o := s.result)
      (b := L * (2 * L + 1)) fun f hf =>
        length_encList_unary_le ((hinv.result_bound f hf).1.trans hn)
          fun v hv => ((hinv.result_bound f hf).2 v hv).trans (max_le hroot hn)
  have hopt {l : List (Option ℕ)} (h1 : l.length ≤ x.adj.length)
      (h2 : ∀ o ∈ l, ∀ v, o = some v → v ≤ x.adj.length) :
      (encList (encSilentOption encUnary) l).length ≤ L * (2 * (L + 1) + 1) :=
    length_encList_le_mul (encSilentOption encUnary) (h1.trans hn) fun o ho =>
      length_encOption_le encUnary fun v hv => by
        simpa only [encUnary_apply, List.length_replicate] using (h2 o ho v hv).trans hn
  have hstack_code : (encList encContractLevel s.stack).length ≤
      L * (2 * (2 * (L * (2 * L + 1)) + 1 + (2 * (3 * L) + 1 +
        (2 * (L * (2 * (L + 1) + 1)) + 1 +
        (2 * (L * (2 * (L + 1) + 1)) + 1 + L)))) + 1) :=
    length_encList_le_mul encContractLevel (hinv.stack_len.trans (hi.trans hfuel))
      fun lvl hlvl => by
        obtain ⟨hp1, hp2, hic, hbe1, hbe2, hbx1, hbx2, hrep⟩ := hinv.stack_bound lvl hlvl
        have c1 :=
          length_encList_unary_le (hp1.trans hn) fun v hv => (hp2 v hv).trans (max_le hroot hn)
        have c2 : (encList encBool lvl.inCycle).length ≤ 3 * L := by
          simpa [Nat.mul_comm] using length_encList_le_mul encBool (hic.trans hn) (b := 1)
            fun _ _ => by simp [encBool_apply]
        have c3 := hopt hbe1 hbe2
        have c4 := hopt hbx1 hbx2
        have c5 : lvl.rep ≤ L := hrep.trans hn
        enc_len [encContractLevel_apply]
  enc_len [encContractState_apply, tableAuxStateBound, encAdjTable, encIntTable, encParentOption]

private theorem expandLevelList_bound {n B : ℕ} {lvl : ContractLevel} {q : List ℕ}
    (hp : ∀ v ∈ lvl.parent, v ≤ B) (hic : lvl.inCycle.length ≤ n)
    (hbe : ∀ o ∈ lvl.bestEntry, ∀ v, o = some v → v ≤ B) (hnB : n ≤ B)
    (hq : ∀ v ∈ q, v ≤ B) :
    (expandLevelList lvl q).length ≤ n ∧ ∀ v ∈ expandLevelList lvl q, v ≤ B := by
  refine ⟨by simp [expandLevelList, hic], fun v hv => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hv
  split_ifs
  · cases lvl.bestExit.getD (q.getD lvl.rep 0) none with
    | none => exact List.getD_le_of_forall_le hp idx
    | some _ =>
      dsimp only [Option.elim_some]
      split_ifs
      · exact List.getD_le_of_forall_le hq lvl.rep
      · exact List.getD_le_of_forall_le hp idx
  · cases h : lvl.bestEntry.getD idx none with
    | none => exact (Nat.le_of_lt ((List.mem_range.mp hidx).trans_le hic)).trans hnB
    | some y =>
      exact (List.getD_mem_or lvl.bestEntry idx none).elim (fun hm => hbe _ hm y h)
        fun hdef => nomatch hdef.symm.trans h
  · exact List.getD_le_of_forall_le hq idx

theorem computableInPolyTime_edmondsTableAuxList :
    ComputableInPolyTime
      (fun x : TableAuxInput => edmondsTableAuxList x.fuel x.root x.adj x.cost)
      encTableAuxInput encParentOption := by
  have hiter : ComputableInPolyTime
      (fun x : TableAuxInput => contractStep^[x.fuel] ⟨x.adj, x.cost, x.root, false, none, []⟩)
      encTableAuxInput encContractState :=
    ComputableInPolyTime.iterate (by polytime) (by polytime)
      computableInPolyTime_contractStep (by growth_poly)
        (fun x _ hi => length_encContractState_le x hi)
  refine optionMapWithInput (by polytime) ?_
  have hlist_f : ComputableInPolyTime
      (fun p : TableAuxInput × List ℕ =>
        (contractStep^[p.1.fuel] ⟨p.1.adj, p.1.cost, p.1.root, false, none, []⟩).stack)
      (encProd encTableAuxInput (encList encUnary)) (encList encContractLevel) :=
    (by polytime : ComputableInPolyTime ContractState.stack encContractState
      (encList encContractLevel)).comp (hiter.comp (fst encTableAuxInput (encList encUnary)))
  have hL_adj (x : TableAuxInput) : x.adj.length ≤ (encTableAuxInput x).length :=
    (SizedListEncoding.length_le (encA := encList encBool)
      (encL := encList (encList encBool)) x.adj).trans (encTableAuxInput_adj_length_le x)
  refine foldl_inv (encA := encContractLevel) (encB := encList encUnary)
    (encL := encList encContractLevel) hlist_f (snd _ _) computableInPolyTime_expandLevelList
    (fun p acc => (∀ v ∈ acc, v ≤ (encList encUnary p.2).length + (encTableAuxInput p.1).length) ∧
      (acc = p.2 ∨ acc.length ≤ p.1.adj.length))
    (fun p => ⟨fun v hv => by
      have h : (encUnary v).length ≤ (encList encUnary p.2).length :=
        SizedListEncoding.length_elem_le p.2 v hv
      simp only [encUnary_apply, List.length_replicate] at h
      omega, .inl rfl⟩)
    (fun p acc lvl hlvl ⟨hacc, _⟩ => by
      have := hL_adj p.1
      have hL_root : p.1.root ≤ (encTableAuxInput p.1).length := by
        simpa only [encUnary_apply, List.length_replicate] using encTableAuxInput_root_length_le p.1
      obtain ⟨_, hp2, hic, _, hbe2, _⟩ := (stateBoundInv_iterate p.1 p.1.fuel).stack_bound lvl hlvl
      have hs := expandLevelList_bound
        (B := (encList encUnary p.2).length + (encTableAuxInput p.1).length)
        (fun v hv => (hp2 v hv).trans (max_le (by omega) (by omega))) hic
        (fun o ho v hv => (hbe2 o ho v hv).trans (by omega)) (by omega) hacc
      exact ⟨hs.2, .inr hs.1⟩)
    (size := fun p => max (encList encUnary p.2).length
      ((encTableAuxInput p.1).length *
        (2 * ((encList encUnary p.2).length + (encTableAuxInput p.1).length) + 1)))
    (by growth_poly)
    fun p acc ⟨hacc, hlen⟩ => hlen.elim (· ▸ le_max_left _ _)
      fun h => (length_encList_unary_le (h.trans (hL_adj p.1)) hacc).trans (le_max_right _ _)

/-! ### Polynomial-time certificates for solvers and deciders -/

attribute [local fun_prop] computableInPolyTime_edmondsTableAuxList

@[local fun_prop]
private theorem computableInPolyTime_rootInBounds :
    ComputableInPolyTime
      (fun inst : ArborescenceInstance => decide ((inst.root : ℤ) < (inst.adj.length : ℤ)))
      encArborescenceInstance encBool := by polytime

@[local fun_prop]
private theorem computableInPolyTime_clampedRoot :
    ComputableInPolyTime clampedRoot encArborescenceInstance encUnary :=
  binary_to_unary_bounded
    (by polytime [clampedRoot])
    (bound := fun inst => inst.adj.length) (by polytime) fun inst => by
      unfold clampedRoot; split_ifs with h
      · exact Nat.le_of_lt (Int.ofNat_lt.mp (of_decide_eq_true h))
      · exact Nat.zero_le _

@[local fun_prop]
private theorem computableInPolyTime_edmondsTableAuxList' {γ : Type} {enc : γ ↪ List Bool}
    {fuel root : γ → ℕ} {adj : γ → List (List Bool)} {cost : γ → List (List ℤ)}
    (hfuel : ComputableInPolyTime fuel enc encUnary)
    (hroot : ComputableInPolyTime root enc encUnary)
    (hadj : ComputableInPolyTime adj enc (encList (encList encBool)))
    (hcost : ComputableInPolyTime cost enc (encList (encList encIntBin))) :
    ComputableInPolyTime (fun x => edmondsTableAuxList (fuel x) (root x) (adj x) (cost x))
      enc encParentOption :=
  computableInPolyTime_edmondsTableAuxList.comp
    (g := fun x => ⟨fuel x, root x, adj x, cost x⟩) (by polytime)

theorem computableInPolyTime_edmondsList :
    ComputableInPolyTime edmondsList encArborescenceInstance encParentOption := by
  polytime [edmondsList]

@[local fun_prop]
private theorem computableInPolyTime_transposeBoolTable :
    ComputableInPolyTime transposeBoolTable
      (encList (encList encBool)) (encList (encList encBool)) := by
  polytime [transposeBoolTable]

@[local fun_prop]
private theorem computableInPolyTime_transposeIntTable {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {cost : γ → List (List ℤ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hcost : ComputableInPolyTime cost enc (encList (encList encIntBin))) :
    ComputableInPolyTime (fun p => transposeIntTable (n p) (cost p))
      enc (encList (encList encIntBin)) := by
  polytime [transposeIntTable]

theorem computableInPolyTime_edmondsOutList :
    ComputableInPolyTime edmondsOutList encArborescenceInstance encParentOption := by
  polytime [edmondsOutList]

attribute [local fun_prop] computableInPolyTime_edmondsList computableInPolyTime_edmondsOutList

theorem computableInPolyTime_minArborescenceDecide :
    ComputableInPolyTime minArborescenceDecide encArborescenceDecInstance encBool := by
  polytime [minArborescenceDecide]

theorem computableInPolyTime_minOutArborescenceDecide :
    ComputableInPolyTime minOutArborescenceDecide encArborescenceDecInstance encBool := by
  polytime [minOutArborescenceDecide]

@[local fun_prop]
private theorem computableInPolyTime_superRootAdjList :
    ComputableInPolyTime superRootAdjList
      (encList (encList encBool)) (encList (encList encBool)) := by
  polytime [superRootAdjList]

@[local fun_prop]
private theorem computableInPolyTime_superRootWeightList {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {weight : γ → List (List ℤ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hweight : ComputableInPolyTime weight enc (encList (encList encIntBin))) :
    ComputableInPolyTime (fun p => superRootWeightList (n p) (weight p))
      enc (encList (encList encIntBin)) := by
  polytime [superRootWeightList]

theorem computableInPolyTime_optimumBranchingList :
    ComputableInPolyTime optimumBranchingList encBranchingInstance (encList encUnary) := by
  polytime [optimumBranchingList]

attribute [local fun_prop] computableInPolyTime_optimumBranchingList

theorem computableInPolyTime_maxBranchingDecide :
    ComputableInPolyTime maxBranchingDecide encBranchingDecInstance encBool := by
  polytime [maxBranchingDecide]

/-! ### Correctness equivalence and `P` membership -/

private def runListAux (r : ℕ) : ℕ → List (List Bool) → List (List ℤ) → Option (List ℕ)
  | 0, _, _ => none
  | fuel + 1, a, c =>
    match selectParentsList a c r with
    | none => none
    | some f =>
      match findCycleList a.length r f with
      | none => some f
      | some x0 =>
        let n := a.length
        let inCycle := cycleMaskList n f x0
        let other := otherCycleCostList n c f inCycle
        let bEntry := bestEntryList n a c inCycle
        let bExit := bestExitList n a c inCycle other
        let a' := contractAdjList n inCycle a bEntry bExit x0 r
        let c' := contractCostList n inCycle c other bEntry bExit x0
        let lvl : ContractLevel := ⟨f, inCycle, bEntry, bExit, x0⟩
        (runListAux r fuel a' c').map (expandLevelList lvl)

private theorem contractStep_of_done {s : ContractState} (h : s.done = true) :
    ∀ k, contractStep^[k] s = s
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply, show contractStep s = s by simp [contractStep, h]]
    exact contractStep_of_done h k

private theorem evalContractState_iterate (r : ℕ) :
    ∀ (fuel : ℕ) (a : List (List Bool)) (c : List (List ℤ)) (st : List ContractLevel),
      let final := contractStep^[fuel] ⟨a, c, r, false, none, st⟩
      final.result.map (fun base => final.stack.foldl (fun q lvl => expandLevelList lvl q) base) =
        (runListAux r fuel a c).map fun base => st.foldl (fun q lvl => expandLevelList lvl q) base
  | 0, _, _, _ => rfl
  | fuel + 1, a, c, st => by
    dsimp only
    rw [Function.iterate_succ_apply]
    cases hsel : selectParentsList a c r with
    | none =>
      simp only [contractStep, hsel, Option.elim_none, Bool.false_eq_true, ↓reduceIte,
        contractStep_of_done (s := ⟨a, c, r, true, none, st⟩) rfl fuel, runListAux]
    | some f =>
      cases hcyc : findCycleList a.length r f with
      | none =>
        simp only [contractStep, hsel, hcyc, Option.elim_some, Option.elim_none, Bool.false_eq_true,
          ↓reduceIte, contractStep_of_done (s := ⟨a, c, r, true, some f, st⟩) rfl fuel, runListAux]
      | some x0 =>
        simp only [contractStep, hsel, hcyc, Option.elim_some, Bool.false_eq_true, ↓reduceIte,
          contractFromParent]
        simpa only [runListAux, hsel, hcyc, Option.map_map, Function.comp_def,
          List.foldl_cons] using evalContractState_iterate r fuel _ _ (_ :: st)

private theorem edmondsTableAuxList_eq_runListAux (fuel r : ℕ) (a : List (List Bool))
    (c : List (List ℤ)) :
    edmondsTableAuxList fuel r a c = runListAux r fuel a c := by
  simpa [edmondsTableAuxList] using evalContractState_iterate r fuel a c []

@[instance_reducible] private def localFinEnum (n : ℕ) : FinEnum (Fin n) :=
  ⟨n, Equiv.refl (Fin n)⟩

private theorem map_enumIdx_toList (V : Type*) [FinEnum V] :
    (FinEnum.toList V).map (fun v => (FinEnum.equiv v).val) = List.range (FinEnum.card V) := by
  change ((List.finRange (FinEnum.card V)).map FinEnum.equiv.symm).map
    (fun v => (FinEnum.equiv v).val) = List.range (FinEnum.card V)
  rw [List.map_map]
  apply List.ext_getElem <;> simp

private theorem enumIdx_eq_iff {V : Type*} [FinEnum V] (a b : V) :
    (FinEnum.equiv a).val = (FinEnum.equiv b).val ↔ a = b :=
  Fin.val_inj.trans FinEnum.equiv.apply_eq_iff_eq

private theorem enumIdx_beq {V : Type*} [FinEnum V] (a b : V) :
    ((FinEnum.equiv a).val == (FinEnum.equiv b).val) = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp [enumIdx_eq_iff])

private theorem foldl_argMinStep_map {V : Type*} (idx : V → ℕ) (pred : V → Bool) (key : V → ℤ)
    (predN : ℕ → Bool) (keyN : ℕ → ℤ)
    (hpred : ∀ w : V, pred w = predN (idx w))
    (hkey : ∀ w : V, pred w = true → key w = keyN (idx w)) :
    ∀ (l : List V) (acc : Option V), (∀ a, acc = some a → pred a = true) →
      ((l.filter pred).foldl (List.argAux fun a b => key a < key b) acc).map idx =
        (l.map idx).foldl (argMinStep predN keyN) (acc.map idx)
  | [], _, _ => rfl
  | x :: xs, acc, hacc => by
    simp only [List.map_cons, List.foldl_cons, argMinStep, ← hpred x]
    cases hx : pred x
    · rw [List.filter_cons_of_neg (by simp [hx])]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact foldl_argMinStep_map idx pred key predN keyN hpred hkey xs acc hacc
    · simp only [List.filter_cons_of_pos hx, List.foldl_cons, ↓reduceIte]
      cases acc with
      | none =>
        exact foldl_argMinStep_map idx pred key predN keyN hpred hkey xs (some x)
          fun _ h => Option.some.inj h ▸ hx
      | some a =>
        simp only [List.argAux, Option.map_some, Option.elim_some, hkey x hx, hkey a (hacc a rfl)]
        by_cases hlt : keyN (idx x) < keyN (idx a)
        · simp only [hlt, decide_true, ↓reduceIte]
          exact foldl_argMinStep_map idx pred key predN keyN hpred hkey xs (some x)
            fun _ h => Option.some.inj h ▸ hx
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact foldl_argMinStep_map idx pred key predN keyN hpred hkey xs (some a) hacc

private theorem argMinRange_enum {V : Type*} [FinEnum V] (pred : V → Bool) (key : V → ℤ)
    (predN : ℕ → Bool) (keyN : ℕ → ℤ)
    (hpred : ∀ w : V, pred w = predN (FinEnum.equiv w).val)
    (hkey : ∀ w : V, pred w = true → key w = keyN (FinEnum.equiv w).val) :
    (((FinEnum.toList V).filter pred).argmin key).map (fun v => (FinEnum.equiv v).val) =
      argMinRange (FinEnum.card V) predN keyN := by
  simpa [List.argmin, argMinRange, map_enumIdx_toList] using
    foldl_argMinStep_map (fun v => (FinEnum.equiv v).val) pred key predN keyN hpred hkey
      (FinEnum.toList V) none fun _ h => by simp at h

/-- Boolean adjacency relation on `V × V` read from row-major table `a` via `FinEnum.equiv`. -/
private def enumAdj {V : Type*} [FinEnum V] (a : List (List Bool)) (u w : V) : Bool :=
  adjAt a (FinEnum.equiv u).val (FinEnum.equiv w).val

/-- Integer arc cost on `V × V` read from row-major table `c` via `FinEnum.equiv`. -/
private def enumCost {V : Type*} [FinEnum V] (c : List (List ℤ)) (u w : V) : ℤ :=
  costAt c (FinEnum.equiv u).val (FinEnum.equiv w).val

private theorem sum_range_filter_map {V : Type*} [FinEnum V] (p : ℕ → Bool) (g : ℕ → ℤ) :
    (((List.range (FinEnum.card V)).filter p).map g).sum =
      ∑ v ∈ Finset.univ.filter (fun v : V => p (FinEnum.equiv v).val = true),
        g (FinEnum.equiv v).val := by
  rw [← map_enumIdx_toList V, List.filter_map, List.map_map]
  change (((FinEnum.toList V).filter (p ∘ fun v => (FinEnum.equiv v).val)).map
    (fun v : V => g (FinEnum.equiv v).val)).sum = _
  rw [← List.sum_toFinset _ ((FinEnum.nodup_toList (α := V)).filter _)]
  congr 1
  ext v
  simp [FinEnum.mem_toList]

private theorem selectParentsList_eq {V : Type*} [FinEnum V] {a : List (List Bool)}
    (ha : a.length = FinEnum.card V) (c : List (List ℤ)) (r : V) :
    match selectParentsList a c (FinEnum.equiv r).val with
    | none => ¬ ∀ v : V, v ≠ r → candidates (enumAdj a) v ≠ []
    | some f =>
      (∀ v : V, v ≠ r → candidates (enumAdj a) v ≠ []) ∧
        f.length = FinEnum.card V ∧
        ∀ v : V, f.getD (FinEnum.equiv v).val 0 =
          (FinEnum.equiv (cheapestParent (enumAdj a) (enumCost c) r v)).val := by
  let fopt (v : ℕ) := if v == (FinEnum.equiv r).val then some (FinEnum.equiv r).val
    else argMinRange (FinEnum.card V) (fun w => adjAt a v w && (w != v)) (fun w => costAt c v w)
  have hfopt (v : V) : fopt (FinEnum.equiv v).val = if v = r then some (FinEnum.equiv r).val
      else ((candidates (enumAdj a) v).argmin (enumCost c v)).map
        (fun u => (FinEnum.equiv u).val) := by
    have harg := argMinRange_enum (fun w => enumAdj a v w && (w != v)) (enumCost c v)
      (fun w => adjAt a (FinEnum.equiv v).val w && (w != (FinEnum.equiv v).val))
      (fun w => costAt c (FinEnum.equiv v).val w)
      (fun w => by
        simp only [enumAdj, _root_.bne, enumIdx_beq]
        rfl) fun _ _ => rfl
    simp only [fopt, enumIdx_beq, ← harg]
    split_ifs <;> simp_all [candidates]
  have hall_iff : ((List.range (FinEnum.card V)).map fopt).all Option.isSome = true ↔
      ∀ v : V, v ≠ r → candidates (enumAdj a) v ≠ [] := by
    rw [← map_enumIdx_toList V, List.map_map, List.all_eq_true]
    simp only [List.mem_map, FinEnum.mem_toList, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Function.comp_apply, hfopt]
    refine forall_congr' fun v => ?_
    by_cases hvr : v = r
    · simp [hvr]
    · simp [hvr, Option.isSome_iff_ne_none, List.argmin_eq_none]
  unfold selectParentsList
  dsimp only
  rw [ha]
  split_ifs with hall
  · refine ⟨hall_iff.mp hall, by simp, fun v => ?_⟩
    rw [List.map_map, List.getD_map_range _ _ (FinEnum.equiv v).isLt]
    change (fopt (FinEnum.equiv v).val).getD 0 = _
    rw [hfopt v]
    unfold cheapestParent
    by_cases hvr : v = r
    · simp [hvr]
    · obtain ⟨m, hm⟩ := List.exists_argmin_eq_some (f := enumCost c v) (hall_iff.mp hall v hvr)
      simp [hvr, hm]
  · exact fun h => hall (hall_iff.mpr h)

private theorem followParent_iterate_eq {V : Type*} [FinEnum V] (f : List ℕ) (fV : V → V)
    (hf : ∀ v : V, f.getD (FinEnum.equiv v).val 0 = (FinEnum.equiv (fV v)).val) (v : V) :
    ∀ k, (followParent f)^[k] (FinEnum.equiv v).val = (FinEnum.equiv (fV^[k] v)).val
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      followParent_iterate_eq f fV hf v k, followParent, hf]

private theorem findCycleList_eq {V : Type*} [FinEnum V] (f : List ℕ) (fV : V → V)
    (hf : ∀ v : V, f.getD (FinEnum.equiv v).val 0 = (FinEnum.equiv (fV v)).val) (r : V) :
    findCycleList (FinEnum.card V) (FinEnum.equiv r).val f =
      (findCycle r fV).map (fun v => (FinEnum.equiv v).val) := by
  unfold findCycleList findCycle
  rw [← map_enumIdx_toList V, List.find?_map]
  congr 1
  refine congrArg (FinEnum.toList V).find? (funext fun x => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_apply, hasCycleFromList, map_enumIdx_toList, Bool.and_eq_true,
    bne_iff_ne, List.any_eq_true, List.mem_range, beq_iff_eq, ne_eq,
    followParent_iterate_eq f fV hf x, enumIdx_eq_iff]

private theorem cycleMaskList_eq {V : Type*} [FinEnum V] (f : List ℕ) (fV : V → V)
    (hf : ∀ v : V, f.getD (FinEnum.equiv v).val 0 = (FinEnum.equiv (fV v)).val) (x0 y : V) :
    (cycleMaskList (FinEnum.card V) f (FinEnum.equiv x0).val).getD (FinEnum.equiv y).val false =
      decide (y ∈ cycleOf fV x0) := by
  refine Bool.eq_iff_iff.mpr ?_
  unfold cycleMaskList
  rw [List.getD_map_range _ _ (FinEnum.equiv y).isLt,
    List.any_eq_true, decide_eq_true_eq, mem_cycleOf]
  simp only [List.mem_range, beq_iff_eq, followParent_iterate_eq f fV hf x0, enumIdx_eq_iff]

private theorem otherCycleCostList_eq {V : Type*} [FinEnum V] (c : List (List ℤ))
    (f : List ℕ) (fV : V → V) (inCycle : List Bool) (C : Finset V)
    (hf : ∀ v : V, f.getD (FinEnum.equiv v).val 0 = (FinEnum.equiv (fV v)).val)
    (hin : ∀ y : V, inCycle.getD (FinEnum.equiv y).val false = decide (y ∈ C))
    {x : V} (hx : x ∈ C) :
    (otherCycleCostList (FinEnum.card V) c f inCycle).getD (FinEnum.equiv x).val 0 =
      ∑ y ∈ C.erase x, enumCost c y (fV y) := by
  unfold otherCycleCostList
  rw [List.getD_map_range _ _ (FinEnum.equiv x).isLt, hin x]
  simp only [hx, decide_true, ↓reduceIte, sum_range_filter_map (V := V)]
  refine Finset.sum_congr (by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, bne_iff_ne, hin,
      decide_eq_true_eq, Finset.mem_erase, ne_eq, enumIdx_eq_iff, and_comm]) fun y _ => by
    simp only [enumCost, hf y]

private theorem contractAdjList_eq {V : Type*} [FinEnum V] {a : List (List Bool)}
    {inCycle : List Bool} {bEntry bExit : List (Option ℕ)} {C : Finset V} {x0 r : V}
    (hin : ∀ y : V, inCycle.getD (FinEnum.equiv y).val false = decide (y ∈ C))
    (hbe : ∀ u : V, (bEntry.getD (FinEnum.equiv u).val none).isSome =
      (FinEnum.toList V).any fun y => decide (y ∈ C) && enumAdj a u y)
    (hbx : ∀ w : V, (bExit.getD (FinEnum.equiv w).val none).isSome =
      (FinEnum.toList V).any fun x => decide (x ∈ C) && enumAdj a x w) :
    enumAdj (contractAdjList (FinEnum.card V) inCycle a bEntry bExit
        (FinEnum.equiv x0).val (FinEnum.equiv r).val) =
      contractAdj (enumAdj a) C x0 r := by
  funext u w
  change adjAt (contractAdjList _ _ _ _ _ _ _) (FinEnum.equiv u).val (FinEnum.equiv w).val = _
  unfold adjAt contractAdjList contractAdj
  rw [List.getD_map_range _ _ (FinEnum.equiv u).isLt,
    List.getD_map_range _ _ (FinEnum.equiv w).isLt,
    hin u, hin w, enumIdx_beq, enumIdx_beq, enumIdx_beq, hbx w, hbe u]
  by_cases huC : u ∈ C <;> by_cases hwC : w ∈ C <;>
    by_cases hux : u = x0 <;> by_cases hwx : w = x0 <;> simp [huC, hwC, hux, hwx, enumAdj]

private theorem contractCostList_eq {V : Type*} [FinEnum V] {a : List (List Bool)}
    {c : List (List ℤ)} {inCycle : List Bool} {other : List ℤ} {bEntry bExit : List (Option ℕ)}
    {fV : V → V} {C : Finset V} {x0 : V}
    (hin : ∀ y : V, inCycle.getD (FinEnum.equiv y).val false = decide (y ∈ C))
    (hother : ∀ {x : V}, x ∈ C →
      other.getD (FinEnum.equiv x).val 0 = ∑ y ∈ C.erase x, enumCost c y (fV y))
    (hbe : ∀ u : V, bEntry.getD (FinEnum.equiv u).val none =
      (bestEntry (enumAdj a) (enumCost c) C u).map (fun y => (FinEnum.equiv y).val))
    (hbx : ∀ w : V, bExit.getD (FinEnum.equiv w).val none =
      (bestExit (enumAdj a) (enumCost c) fV C w).map (fun x => (FinEnum.equiv x).val)) :
    enumCost (contractCostList (FinEnum.card V) inCycle c other bEntry bExit
        (FinEnum.equiv x0).val) =
      contractCost (enumAdj a) (enumCost c) fV C x0 := by
  funext u w
  change costAt (contractCostList _ _ _ _ _ _ _) (FinEnum.equiv u).val (FinEnum.equiv w).val = _
  unfold costAt contractCostList contractCost
  rw [List.getD_map_range _ _ (FinEnum.equiv u).isLt,
    List.getD_map_range _ _ (FinEnum.equiv w).isLt, hin u, enumIdx_beq, enumIdx_beq]
  by_cases huC : u ∈ C
  · simp only [huC, decide_true, ↓reduceIte]
    by_cases hux : u = x0
    · simp only [hux, decide_true, ↓reduceIte, hbx w]
      cases hbo : bestExit (enumAdj a) (enumCost c) fV C w with
      | none => rfl
      | some x =>
        have hxC : x ∈ C := of_decide_eq_true
          (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.argmin_mem hbo)).2).1
        simp only [Option.map_some, Option.elim_some, exitCost, enumCost, hother hxC]
    · simp [hux]
  · simp only [huC, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hwx : w = x0
    · simp only [hwx, decide_true, ↓reduceIte, hbe u]
      cases bestEntry (enumAdj a) (enumCost c) C u <;> rfl
    · simp [hwx, enumCost]

private theorem expandLevelList_eq {V : Type*} [FinEnum V] {a : List (List Bool)}
    {c : List (List ℤ)} {f qL : List ℕ} {inCycle : List Bool} {bEntry bExit : List (Option ℕ)}
    {fV qV : V → V} {C : Finset V} {x0 : V} (hic_len : inCycle.length = FinEnum.card V)
    (hin : ∀ y : V, inCycle.getD (FinEnum.equiv y).val false = decide (y ∈ C))
    (hf : ∀ v : V, f.getD (FinEnum.equiv v).val 0 = (FinEnum.equiv (fV v)).val)
    (hq : ∀ v : V, qL.getD (FinEnum.equiv v).val 0 = (FinEnum.equiv (qV v)).val)
    (hbe : ∀ u : V, bEntry.getD (FinEnum.equiv u).val none =
      (bestEntry (enumAdj a) (enumCost c) C u).map (fun y => (FinEnum.equiv y).val))
    (hbx : ∀ w : V, bExit.getD (FinEnum.equiv w).val none =
      (bestExit (enumAdj a) (enumCost c) fV C w).map (fun x => (FinEnum.equiv x).val)) :
    ∀ v : V, (expandLevelList ⟨f, inCycle, bEntry, bExit, (FinEnum.equiv x0).val⟩ qL).getD
        (FinEnum.equiv v).val 0 =
      (FinEnum.equiv (expandParent (enumAdj a) (enumCost c) fV C x0 qV v)).val := by
  intro v
  unfold expandLevelList expandParent
  rw [List.getD_map_range _ _ (hic_len.symm ▸ (FinEnum.equiv v).isLt)]
  dsimp only
  rw [hin v, hq x0, hq v, hbx (qV x0), enumIdx_beq]
  by_cases hvC : v ∈ C
  · simp only [hvC, decide_true, ↓reduceIte]
    cases bestExit (enumAdj a) (enumCost c) fV C (qV x0) with
    | none => exact hf v
    | some x =>
      simp only [Option.map_some, Option.elim_some, enumIdx_beq]
      split_ifs <;> simp_all
  · simp only [hvC, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hqvx : qV v = x0
    · simp only [hqvx, decide_true, ↓reduceIte, hbe v]
      cases bestEntry (enumAdj a) (enumCost c) C v <;> rfl
    · simp [hqvx]

private theorem runListAux_eq_edmondsAux {V : Type*} [FinEnum V] (r : V) :
    ∀ (fuel : ℕ) (a : List (List Bool)) (c : List (List ℤ)), a.length = FinEnum.card V →
      match runListAux (FinEnum.equiv r).val fuel a c,
          edmondsAux r fuel (enumAdj a) (enumCost c) with
      | none, none => True
      | some pL, some pV =>
        pL.length = FinEnum.card V ∧
          ∀ v : V, pL.getD (FinEnum.equiv v).val 0 = (FinEnum.equiv (pV v)).val
      | _, _ => False
  | 0, _, _, _ => trivial
  | fuel + 1, a, c, ha_len => by
    have hsel := selectParentsList_eq ha_len c r
    unfold runListAux edmondsAux
    cases hselL : selectParentsList a c (FinEnum.equiv r).val with
    | none =>
      rw [hselL] at hsel
      simp only [hsel, ↓reduceIte]
    | some f =>
      rw [hselL] at hsel
      obtain ⟨hcond, hf_len, hf_eq⟩ := hsel
      set fV := cheapestParent (enumAdj a) (enumCost c) r
      split_ifs
      simp only [ha_len]
      have hcyc := findCycleList_eq f fV hf_eq r
      cases hcycV : findCycle r fV with
      | none =>
        simp only [hcyc, hcycV, Option.map_none]
        exact ⟨hf_len, hf_eq⟩
      | some x0 =>
        simp only [hcyc, hcycV, Option.map_some]
        set C := cycleOf fV x0
        set inCycle := cycleMaskList (FinEnum.card V) f (FinEnum.equiv x0).val
        set other := otherCycleCostList (FinEnum.card V) c f inCycle
        set bEntry := bestEntryList (FinEnum.card V) a c inCycle
        set bExit := bestExitList (FinEnum.card V) a c inCycle other
        have hin (y : V) : inCycle.getD (FinEnum.equiv y).val false = decide (y ∈ C) :=
          cycleMaskList_eq f fV hf_eq x0 y
        have hother {x : V} (hx : x ∈ C) :
            other.getD (FinEnum.equiv x).val 0 = ∑ y ∈ C.erase x, enumCost c y (fV y) :=
          otherCycleCostList_eq c f fV inCycle C hf_eq hin hx
        have hbe (u : V) : bEntry.getD (FinEnum.equiv u).val none =
            (bestEntry (enumAdj a) (enumCost c) C u).map (fun y => (FinEnum.equiv y).val) := by
          unfold bEntry bestEntryList bestEntry
          rw [List.getD_map_range _ _ (FinEnum.equiv u).isLt]
          exact (argMinRange_enum _ _ _ _ (fun y => by rw [enumAdj, hin]) fun _ _ => rfl).symm
        have hbx (w : V) : bExit.getD (FinEnum.equiv w).val none =
            (bestExit (enumAdj a) (enumCost c) fV C w).map (fun x => (FinEnum.equiv x).val) := by
          unfold bExit bestExitList bestExit
          rw [List.getD_map_range _ _ (FinEnum.equiv w).isLt]
          refine (argMinRange_enum _ _ _ _ (fun x => by rw [enumAdj, hin]) fun x hx => ?_).symm
          simp only [exitCost, enumCost,
            hother (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hx).1)]
        have hih := runListAux_eq_edmondsAux r fuel
          (contractAdjList (FinEnum.card V) inCycle a bEntry bExit
            (FinEnum.equiv x0).val (FinEnum.equiv r).val)
          (contractCostList (FinEnum.card V) inCycle c other bEntry bExit (FinEnum.equiv x0).val)
          (by simp [contractAdjList])
        rw [contractAdjList_eq hin
            (fun u => by rw [hbe u, Option.isSome_map, bestEntry, List.isSome_argmin_filter])
            (fun w => by rw [hbx w, Option.isSome_map, bestExit, List.isSome_argmin_filter]),
          contractCostList_eq hin hother hbe hbx] at hih
        cases hrL : runListAux (FinEnum.equiv r).val fuel _ _ <;>
          cases hrV : edmondsAux r fuel (contractAdj (enumAdj a) C x0 r)
            (contractCost (enumAdj a) (enumCost c) fV C x0) <;> simp only [hrL, hrV] at hih ⊢
        · simp only [Option.map_none]
        · exact ⟨by simp [expandLevelList, inCycle, cycleMaskList],
            expandLevelList_eq (by simp [inCycle, cycleMaskList]) hin hf_eq hih.2 hbe hbx⟩

private theorem arcCost_parentDigraph_eq_sum_range {n : ℕ} {c : Fin n → Fin n → ℤ}
    {cL : ℕ → ℕ → ℤ} (hc : ∀ u w : Fin n, c u w = cL u.val w.val)
    (r : Fin n) (p : Fin n → Fin n) (pL : List ℕ)
    (hp : ∀ v : Fin n, pL.getD v.val 0 = (p v).val) :
    arcCost (Digraph.parentDigraph r p) c =
      (((List.range n).filter fun v => v != r.val).map fun v => cL v (pL.getD v 0)).sum := by
  let _ := localFinEnum n
  rw [arcCost_parentDigraph]
  change _ = (((List.range (FinEnum.card (Fin n))).filter _).map _).sum
  rw [sum_range_filter_map (V := Fin n)]
  refine Finset.sum_congr (by
    ext v
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
      bne_iff_ne, ne_eq]
    exact Fin.val_inj.not.symm) fun v _ => by
    change c v (p v) = cL v.val (pL.getD v.val 0)
    rw [hc, hp v]

/-- Shared core of the bounded-cost decision procedures: a list run `runListAux` matching a digraph
`G` and cost `cV` decides whether `G` has a spanning in-arborescence rooted at `r` of cost `≤ θ`. -/
private theorem runListAux_decide_iff {n : ℕ} {G : Digraph (Fin n)} [DecidableRel G.Adj]
    {a : List (List Bool)} {c : List (List ℤ)} {cV : Fin n → Fin n → ℤ} {cL : ℕ → ℕ → ℤ}
    (ha : a.length = n) (hG : ∀ u w : Fin n, adjAt a u.val w.val = decide (G.Adj u w))
    (hc : ∀ u w : Fin n, costAt c u.val w.val = cV u w)
    (hcL : ∀ u w : Fin n, cV u w = cL u.val w.val) (r : Fin n) (θ : ℤ) :
    (runListAux r.val n a c).elim false (fun pL => decide ((((List.range n).filter
        fun v => v != r.val).map fun v => cL v (pL.getD v 0)).sum ≤ θ)) = true ↔
      ∃ T : Digraph (Fin n), T.IsInArborescence r ∧ T ≤ G ∧
        @arcCost (Fin n) ℤ (Fin.fintype n) _ T (Classical.decRel _) cV ≤ θ := by
  let _ : FinEnum (Fin n) := localFinEnum n
  have hrun := runListAux_eq_edmondsAux (V := Fin n) r n a c ha
  rw [show (FinEnum.equiv r).val = r.val from rfl,
    show enumAdj a = fun u w : Fin n => decide (G.Adj u w) from funext₂ hG,
    show enumCost c = cV from funext₂ hc,
    show edmondsAux r n (fun u w => decide (G.Adj u w)) cV = edmonds G cV r from rfl] at hrun
  have hspec := edmonds_spec (G := G) (c := cV) (r := r)
  have hcost (t : Fin n → Fin n) : @parentCost _ _ FinEnum.instFintype _ _ cV r t =
      @arcCost (Fin n) ℤ (Fin.fintype n) _ (Digraph.parentDigraph r t) (Classical.decRel _) cV :=
    (@arcCost_parentDigraph _ _ FinEnum.instFintype _ _ r t cV).symm.trans
      (arcCost_congr _ _ _ _ rfl cV)
  cases ho : runListAux r.val n a c <;> cases hoV : edmonds G cV r <;>
    simp only [ho, hoV] at hrun
  · simp only [Option.elim_none, Bool.false_eq_true, false_iff, not_exists]
    rintro T ⟨hT, hTG, -⟩
    obtain ⟨t, htr, rfl⟩ := hT.exists_parentDigraph_eq
    exact hspec.2 hoV t ((isInArborescenceParent_iff htr).mpr ⟨hT, hTG⟩)
  · rename_i pL p
    obtain ⟨hp, hmin⟩ := hspec.1 p hoV
    rw [Option.elim_some, decide_eq_true_eq, ← arcCost_parentDigraph_eq_sum_range hcL r p pL hrun.2,
      arcCost_congr _ (Fin.fintype n) _ (Classical.decRel _) rfl cV]
    obtain ⟨hT, hTG⟩ := (isInArborescenceParent_iff hp.root).mp hp
    refine ⟨fun hle => ⟨_, hT, hTG, hle⟩, fun ⟨T, hT', hTG', hle⟩ => ?_⟩
    obtain ⟨t, htr, rfl⟩ := hT'.exists_parentDigraph_eq
    exact (hcost p ▸ hcost t ▸ hmin t ((isInArborescenceParent_iff htr).mpr ⟨hT', hTG'⟩)).trans hle

theorem minArborescenceDecide_eq_true_iff (d : ArborescenceDecInstance) :
    minArborescenceDecide d = true ↔ d ∈ minArborescenceDec := by
  unfold minArborescenceDecide minArborescenceDec edmondsList clampedRoot
  by_cases hr : d.inst.root < d.inst.adj.length
  · simp only [show ((d.inst.root : ℤ) < d.inst.adj.length) by omega, decide_true, ↓reduceIte,
      edmondsTableAuxList_eq_runListAux, Set.mem_ofPred_eq, exists_prop_of_true hr]
    exact runListAux_decide_iff (G := tableDigraph d.inst.adj) (cV := tableCost d.inst.cost)
      rfl (fun u w => by cases h : adjAt d.inst.adj u.val w.val <;> simp [tableDigraph, h])
      (fun _ _ => rfl) (fun _ _ => rfl) ⟨d.inst.root, hr⟩ _
  · simp [hr]

theorem minArborescenceDec_mem_P :
    minArborescenceDec ∈ Cslib.Complexity.P encArborescenceDecInstance :=
  ⟨minArborescenceDecide, computableInPolyTime_minArborescenceDecide,
    fun d => (minArborescenceDecide_eq_true_iff d).symm⟩

private theorem arcCost_reverse {V β : Type*} [Fintype V] [AddCommMonoid β]
    (T : Digraph V) [DecidableRel T.Adj] [DecidableRel T.reverse.Adj] (c : V → V → β) :
    arcCost T.reverse (fun u w => c w u) = arcCost T c :=
  Finset.sum_equiv (Equiv.prodComm V V) (fun _ => by simp [Digraph.reverse_adj]) fun _ _ => rfl

theorem minOutArborescenceDecide_eq_true_iff (d : ArborescenceDecInstance) :
    minOutArborescenceDecide d = true ↔ d ∈ minOutArborescenceDec := by
  unfold minOutArborescenceDecide minOutArborescenceDec edmondsOutList clampedRoot
  by_cases hr : d.inst.root < d.inst.adj.length
  · simp only [show ((d.inst.root : ℤ) < d.inst.adj.length) by omega, decide_true, ↓reduceIte,
      edmondsTableAuxList_eq_runListAux, Set.mem_ofPred_eq, exists_prop_of_true hr]
    refine (runListAux_decide_iff (G := (tableDigraph d.inst.adj).reverse)
      (cV := fun u w => tableCost d.inst.cost w u) (cL := fun u w => costAt d.inst.cost w u)
      (by simp [transposeBoolTable])
      (fun u w => by simp [adjAt, transposeBoolTable, tableDigraph, Digraph.reverse_adj])
      (fun u w => by simp [costAt, transposeIntTable, tableCost])
      (fun _ _ => rfl) ⟨d.inst.root, hr⟩ _).trans
      ⟨fun ⟨T, hT, hTG, hle⟩ => ⟨T.reverse, hT, fun _ _ h => hTG h,
        (@arcCost_reverse _ _ _ _ T.reverse (Classical.decRel _)
          (Classical.decRel _) _).symm.trans_le hle⟩,
       fun ⟨T, hT, hTG, hle⟩ => ⟨T.reverse, hT, fun _ _ h => hTG h,
        (@arcCost_reverse _ _ _ _ T (Classical.decRel _) (Classical.decRel _) _).trans_le hle⟩⟩
  · simp [hr]

theorem minOutArborescenceDec_mem_P :
    minOutArborescenceDec ∈ Cslib.Complexity.P encArborescenceDecInstance :=
  ⟨minOutArborescenceDecide, computableInPolyTime_minOutArborescenceDecide,
    fun d => (minOutArborescenceDecide_eq_true_iff d).symm⟩

theorem maxBranchingDecide_eq_true_iff (d : BranchingDecInstance) :
    maxBranchingDecide d = true ↔ d ∈ maxBranchingDec := by
  classical
  set n := d.inst.adj.length
  let _ : FinEnum (Fin n) := localFinEnum n
  let _ : FinEnum (Option (Fin n)) := optionFinEnum (Fin n)
  let G : Digraph (Fin n) := tableDigraph d.inst.adj
  let w : Fin n → Fin n → ℤ := tableCost d.inst.weight
  have hidx_none : (FinEnum.equiv (none : Option (Fin n))).val = n := rfl
  have hidx_some (v : Fin n) : (FinEnum.equiv (some v : Option (Fin n))).val = v.val := rfl
  have hadj : enumAdj (V := Option (Fin n)) (superRootAdjList d.inst.adj) =
      fun u v => decide (G.superRootDigraph.Adj u v) := funext₂ fun u v => by
    cases u <;> cases v <;> simp [enumAdj, adjAt, superRootAdjList, hidx_none, hidx_some, G,
      Digraph.superRootDigraph, tableDigraph, Nat.ne_of_lt, n]
  have hwt : enumCost (V := Option (Fin n)) (superRootWeightList n d.inst.weight) =
      superRootCost w := funext₂ fun u v => by
    cases u <;> cases v <;> simp [enumCost, costAt, superRootWeightList, hidx_none, hidx_some, w,
      superRootCost, tableCost, Nat.ne_of_lt, n]
  obtain ⟨pV, hpV⟩ := edmonds_superRootDigraph_isSome G w
  have hrun := runListAux_eq_edmondsAux (V := Option (Fin n)) none (n + 1)
    (superRootAdjList d.inst.adj) (superRootWeightList n d.inst.weight)
    (show (superRootAdjList d.inst.adj).length = n + 1 by simp [superRootAdjList, n])
  rw [hadj, hwt, show edmondsAux none (n + 1) _ _ = some pV from hpV, hidx_none] at hrun
  cases hL : runListAux n (n + 1) (superRootAdjList d.inst.adj)
      (superRootWeightList n d.inst.weight) with
  | none => simp [hL] at hrun
  | some pL =>
    simp only [hL] at hrun
    have hopt_get (v : Fin n) :
        (optimumBranchingList d.inst).getD v.val 0 = (optimumBranchingParent G w v).val := by
      dsimp only [optimumBranchingList, optimumBranchingParent, restrictParent]
      rw [edmondsTableAuxList_eq_runListAux, hL, hpV, Option.elim_some,
        List.getD_map_range _ _ v.isLt, ← hidx_some v, hrun.2 (some v)]
      cases hp : pV (some v) with
      | none => simp [restrictParent, hp, hidx_none, hidx_some, n]
      | some u => simp [restrictParent, hp, hidx_some, Nat.ne_of_lt u.isLt, n]
    have hsum : (((List.range n).filter fun v =>
          (optimumBranchingList d.inst).getD v 0 != v).map fun v =>
          costAt d.inst.weight ((optimumBranchingList d.inst).getD v 0) v).sum =
        @arcCost (Fin n) ℤ FinEnum.instFintype _ (optimumBranching G w) _ w := by
      refine (sum_range_filter_map (V := Fin n) _ _).trans ?_
      dsimp only [arcCost]
      refine Finset.sum_bij (fun v _ => (optimumBranchingParent G w v, v))
        (fun v hv => by
          rw [Finset.mem_filter, optimumBranching, Digraph.branchingDigraph_adj]
          exact ⟨(@instFintypeProd _ _ FinEnum.instFintype FinEnum.instFintype).complete _,
            fun h => bne_iff_ne.mp (Finset.mem_filter.mp hv).2
              ((hopt_get v).trans (congrArg Fin.val h)), rfl⟩)
        (fun _ _ _ _ h => (Prod.mk.inj h).2)
        (fun ⟨u, v⟩ h => by
          rw [Finset.mem_filter, optimumBranching, Digraph.branchingDigraph_adj] at h
          exact ⟨v, Finset.mem_filter.mpr ⟨FinEnum.instFintype.complete _,
            bne_iff_ne.mpr fun heq => h.2.1 (Fin.ext ((hopt_get v).symm.trans heq))⟩,
            Prod.ext h.2.2 rfl⟩)
        fun v _ => congrArg (fun x => costAt d.inst.weight x v.val) (hopt_get v)
    obtain ⟨hB, hBG, hmax⟩ := optimumBranching_spec G w
    dsimp only [maxBranchingDecide, maxBranchingDec, Set.mem_ofPred_eq]
    rw [hsum, decide_eq_true_eq]
    exact ⟨fun h => ⟨optimumBranching G w, hB, hBG, by rwa [arcCost_congr _ _ _ _ rfl w]⟩,
      fun ⟨B, hB', hBG', hle⟩ => hle.trans <| (arcCost_congr _ _ _ _ rfl w).symm ▸
        (hmax B hB' hBG').trans_eq (arcCost_congr _ _ _ _ rfl w)⟩

theorem maxBranchingDec_mem_P :
    maxBranchingDec ∈ Cslib.Complexity.P encBranchingDecInstance :=
  ⟨maxBranchingDecide, computableInPolyTime_maxBranchingDecide,
    fun d => (maxBranchingDecide_eq_true_iff d).symm⟩

end Cslib.Algorithms.Lean.Arborescence
