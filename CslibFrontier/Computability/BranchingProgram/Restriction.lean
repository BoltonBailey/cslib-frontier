/-
Copyright (c) 2026 Uladzislau Artsemyeu, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Query counts, coordinate flipping, and partial-assignment restriction for branching programs

This module provides structural operations on deterministic branching programs (`BranchingProgram`):

* **Query-node counting (`BranchingProgram.Nodes.queriesIn`, `BranchingProgram.queriesIn`,
  `BranchingProgram.Nodes.branchCount`, `BranchingProgram.branchCount`):** collecting the indices of
  `.branch` nodes querying coordinates in a finset `S` and counting all `.branch` nodes. Every
  essential coordinate of `P.eval` must be queried at least once
  (`BranchingProgram.one_le_card_queriesIn_of_essential`).
* **Coordinate polarity flipping (`BranchingProgram.flipCoords`):** flipping input bits according to
  `s : ι → Bool` without changing query counts.
* **Exact partial-assignment restriction with two-sink compression (`BranchingProgram.restrict`):**
  every `.branch` node reading a coordinate fixed by `ρ : PartialAssignment ι` is bypassed and
  removed, while all sinks merge into the canonical two-sink base (`Nodes.twoSink`), preserving
  evaluation (`(P.restrict ρ).eval x = P.eval (ρ.fill x)`) and retaining exactly
  `#(P.queriesIn ρ.free)` query nodes (`BranchingProgram.branchCount_restrict`,
  `BranchingProgram.size_restrict`).

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.Nodes.queriesIn`,
  `Cslib.BranchingPrograms.BranchingProgram.queriesIn`: finset of node indices querying a coordinate
  in `Y`.
* `Cslib.BranchingPrograms.BranchingProgram.Nodes.branchCount`,
  `Cslib.BranchingPrograms.BranchingProgram.branchCount`: total number of query (`.branch`) nodes.
* `Cslib.BranchingPrograms.BranchingProgram.Nodes.twoSink`,
  `Cslib.BranchingPrograms.BranchingProgram.Nodes.sinkIdx`: canonical two-sink base table and sink
  indices.
* `Cslib.BranchingPrograms.BranchingProgram.Nodes.flipCoords`,
  `Cslib.BranchingPrograms.BranchingProgram.flipCoords`: coordinate-polarity flipping.
* `Cslib.BranchingPrograms.BranchingProgram.restrict`: partial-assignment restriction with two-sink
  compression.

## Main results

* `Cslib.BranchingPrograms.BranchingProgram.Nodes.card_queriesIn_eq_sum`,
  `Cslib.BranchingPrograms.BranchingProgram.branchCount_eq_sum_card_queriesIn`: additive
  decomposition of query counts by coordinate.
* `Cslib.BranchingPrograms.BranchingProgram.eval_restrict`,
  `Cslib.BranchingPrograms.BranchingProgram.branchCount_restrict`,
  `Cslib.BranchingPrograms.BranchingProgram.size_restrict`: evaluation and exact query/node counts
  under partial-assignment restriction.
* `Cslib.BranchingPrograms.BranchingProgram.one_le_card_queriesIn_of_essential`: every essential
  coordinate is queried at least once.
-/

public section

namespace Cslib.BranchingPrograms

open Cslib.BitString Finset

namespace BranchingProgram

variable {ι κ α : Type*}

namespace Nodes

/-! ### Query-node sets and counts -/

/-- Indices of nodes in `P` that query a coordinate in `Y`. -/
@[expose] def queriesIn [DecidableEq ι] (Y : Finset ι) : {n : ℕ} → Nodes ι α n → Finset (Fin n)
  | _, .empty => ∅
  | n + 1, .node P step =>
    let prev := (P.queriesIn Y).map Fin.castSuccEmb
    match step with
    | .sink _ => prev
    | .branch i _ => if i ∈ Y then insert (Fin.last n) prev else prev

@[simp] theorem queriesIn_empty [DecidableEq ι] (Y : Finset ι) :
    (Nodes.empty : Nodes ι α 0).queriesIn Y = ∅ :=
  rfl

/-- A new sink keeps exactly the earlier query indices. -/
@[simp] theorem queriesIn_node_sink [DecidableEq ι] (Y : Finset ι) {n : ℕ} (P : Nodes ι α n)
    (b : Bool) :
    (P.node (.sink b)).queriesIn Y = (P.queriesIn Y).map Fin.castSuccEmb :=
  rfl

/-- A new branch adds its index exactly when its variable lies in the block. -/
@[simp] theorem queriesIn_node_branch [DecidableEq ι] (Y : Finset ι) {n : ℕ} (P : Nodes ι α n)
    (i : ι) (next : α → Fin n) :
    (P.node (.branch i next)).queriesIn Y =
      if i ∈ Y then insert (Fin.last n) ((P.queriesIn Y).map Fin.castSuccEmb)
      else (P.queriesIn Y).map Fin.castSuccEmb :=
  rfl

theorem card_queriesIn_node_sink [DecidableEq ι] (Y : Finset ι) {n : ℕ}
    (P : Nodes ι α n) (b : Bool) :
    #((P.node (.sink b)).queriesIn Y) = #(P.queriesIn Y) := by
  rw [queriesIn_node_sink, Finset.card_map]

theorem card_queriesIn_node_branch [DecidableEq ι] (Y : Finset ι) {n : ℕ}
    (P : Nodes ι α n) (i : ι) (next : α → Fin n) :
    #((P.node (.branch i next)).queriesIn Y) = #(P.queriesIn Y) + if i ∈ Y then 1 else 0 := by
  rw [queriesIn_node_branch]
  split_ifs with hi
  · rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]), Finset.card_map]
  · rw [Finset.card_map, Nat.add_zero]

/-- Number of query (`.branch`) nodes in a topological branching-program node table. -/
@[expose] def branchCount : {k : ℕ} → Nodes ι α k → ℕ
  | _, .empty => 0
  | _, .node P (.sink _) => P.branchCount
  | _, .node P (.branch _ _) => P.branchCount + 1

theorem branchCount_le_size : ∀ {k : ℕ} (P : Nodes ι α k), P.branchCount ≤ k
  | _, .empty => le_rfl
  | _, .node P (.sink _) => (branchCount_le_size P).trans (Nat.le_succ _)
  | _, .node P (.branch _ _) => Nat.succ_le_succ (branchCount_le_size P)

theorem card_queriesIn_le_branchCount [DecidableEq ι] (S : Finset ι) :
    ∀ {k : ℕ} (P : Nodes ι α k), #(P.queriesIn S) ≤ P.branchCount
  | _, .empty => le_rfl
  | _, .node P (.sink _) =>
      (card_queriesIn_node_sink S P _).trans_le (card_queriesIn_le_branchCount S P)
  | _, .node P (.branch _ _) => by
    rw [card_queriesIn_node_branch, branchCount]
    have := card_queriesIn_le_branchCount S P
    split_ifs <;> omega

theorem card_queriesIn_univ [DecidableEq ι] [Fintype ι] :
    ∀ {k : ℕ} (P : Nodes ι α k), #(P.queriesIn univ) = P.branchCount
  | _, .empty => rfl
  | _, .node P (.sink _) => (card_queriesIn_node_sink univ P _).trans (card_queriesIn_univ P)
  | _, .node P (.branch _ _) => by simp [branchCount, card_queriesIn_univ P]

theorem card_queriesIn_eq_sum [DecidableEq ι] (S : Finset ι) :
    ∀ {k : ℕ} (P : Nodes ι α k), #(P.queriesIn S) = ∑ i ∈ S, #(P.queriesIn {i})
  | _, .empty => by simp
  | _, .node P (.sink _) => by
    simp [card_queriesIn_eq_sum S P]
  | _, .node P (.branch j _) => by
    simp only [card_queriesIn_node_branch, card_queriesIn_eq_sum S P, Finset.sum_add_distrib,
      mem_singleton]
    congr 1
    by_cases hj : j ∈ S <;> simp [hj]

theorem branchCount_eq_sum_card_queriesIn [DecidableEq ι] [Fintype ι] {k : ℕ} (P : Nodes ι α k) :
    P.branchCount = ∑ i : ι, #(P.queriesIn {i}) := by
  rw [← card_queriesIn_univ, card_queriesIn_eq_sum]

@[simp] theorem branchCount_rename (f : ι → κ) :
    ∀ {k : ℕ} (P : Nodes ι α k), (P.rename f).branchCount = P.branchCount
  | _, .empty => rfl
  | _, .node P (.sink _) => branchCount_rename f P
  | _, .node P (.branch _ _) => by
    simp [Nodes.rename, Step.rename, branchCount, branchCount_rename f P]

/-! ### Coordinate flipping -/

/-- Flipping coordinate polarities `s : ι → Bool` in a Boolean branching-program table. -/
@[expose] def flipCoords (s : ι → Bool) : {k : ℕ} → Nodes ι Bool k → Nodes ι Bool k
  | _, .empty => .empty
  | _, .node P (.sink b) => .node (P.flipCoords s) (.sink b)
  | _, .node P (.branch i next) => .node (P.flipCoords s) (.branch i fun a => next (a ^^ s i))

@[simp] theorem eval_flipCoords (s : ι → Bool) (x : ι → Bool) :
    ∀ {k : ℕ} (P : Nodes ι Bool k) (v : Fin k),
      (P.flipCoords s).eval x v = P.eval (fun i => x i ^^ s i) v
  | _, .empty, v => v.elim0
  | _, .node P (.sink _), v => by
    induction v using Fin.lastCases with
    | last => simp [flipCoords]
    | cast u => simp [flipCoords, eval_flipCoords s x P u]
  | _, .node P (.branch _ _), v => by
    induction v using Fin.lastCases with
    | last => simp [flipCoords, eval_flipCoords s x P]
    | cast u => simp [flipCoords, eval_flipCoords s x P u]

@[simp] theorem branchCount_flipCoords (s : ι → Bool) :
    ∀ {k : ℕ} (P : Nodes ι Bool k), (P.flipCoords s).branchCount = P.branchCount
  | _, .empty => rfl
  | _, .node P (.sink _) => branchCount_flipCoords s P
  | _, .node P (.branch _ _) => by simp [flipCoords, branchCount, branchCount_flipCoords s P]

/-! ### Canonical two-sink base and partial-assignment restriction -/

/-- Canonical two-sink base table: node `0` returns `false` and node `1` returns `true`. -/
@[expose] def twoSink (ι : Type*) : Nodes ι Bool 2 :=
  .node (.node .empty (.sink false)) (.sink true)

/-- The index of the canonical sink for `b : Bool` inside any table of length `m + 2`. -/
@[expose] def sinkIdx {m : ℕ} (b : Bool) : Fin (m + 2) :=
  if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

@[simp] theorem branchCount_twoSink : (twoSink ι).branchCount = 0 := rfl

@[simp] theorem card_queriesIn_twoSink [DecidableEq ι] (S : Finset ι) :
    #((twoSink ι).queriesIn S) = 0 := rfl

@[simp] theorem eval_twoSink_sinkIdx (x : ι → Bool) (b : Bool) :
    (twoSink ι).eval x (sinkIdx b) = b := by
  cases b <;> rfl

/-- Recursive partial-assignment restriction on `Nodes ι Bool k` with simultaneous two-sink
compression: every node querying a fixed coordinate (`ρ i = some b`) is bypassed and removed,
leaving a table of exact size `m + 2` (with `m = #(P.queriesIn ρ.free)` when `ι` is finite). -/
private def restrictAux (ρ : PartialAssignment ι) :
    {k : ℕ} → Nodes ι Bool k → (m : ℕ) × Nodes ι Bool (m + 2) × (Fin k → Fin (m + 2))
  | _, .empty => ⟨0, twoSink ι, Fin.elim0⟩
  | _, .node P (.sink b) =>
    let ⟨m, Q, idx⟩ := P.restrictAux ρ
    ⟨m, Q, Fin.lastCases (sinkIdx b) idx⟩
  | _, .node P (.branch i next) =>
    let ⟨m, Q, idx⟩ := P.restrictAux ρ
    match ρ i with
    | some b => ⟨m, Q, Fin.lastCases (idx (next b)) idx⟩
    | none =>
      ⟨m + 1, Q.node (.branch i fun a => idx (next a)),
        Fin.lastCases (Fin.last (m + 2)) fun u => (idx u).castSucc⟩

private theorem restrictAux_spec (ρ : PartialAssignment ι) :
    ∀ {k : ℕ} (P : Nodes ι Bool k),
      let r := P.restrictAux ρ
      r.2.1.branchCount = r.1 ∧
      (∀ x b, r.2.1.eval x (sinkIdx b) = b) ∧
      (∀ x v, r.2.1.eval x (r.2.2 v) = P.eval (ρ.fill x) v)
  | _, .empty => ⟨rfl, fun x b => eval_twoSink_sinkIdx x b, fun _ v => v.elim0⟩
  | _, .node P (.sink b) => by
    have ih := restrictAux_spec ρ P
    dsimp only [restrictAux]
    refine ⟨ih.1, ih.2.1, fun x v => ?_⟩
    induction v using Fin.lastCases with
    | last => simp [ih.2.1]
    | cast u => simp [ih.2.2]
  | _, .node P (.branch i next) => by
    have ih := restrictAux_spec ρ P
    dsimp only [restrictAux]
    cases hρ : ρ i with
    | some b =>
      refine ⟨ih.1, ih.2.1, fun x v => ?_⟩
      induction v using Fin.lastCases with
      | last => simp [PartialAssignment.fill_of_eq_some hρ, ih.2.2]
      | cast u => simp [ih.2.2]
    | none =>
      refine ⟨by simp [branchCount, ih.1], fun x b => ?_, fun x v => ?_⟩
      · rw [show (sinkIdx (m := (P.restrictAux ρ).1 + 1) b) =
            (sinkIdx (m := (P.restrictAux ρ).1) b).castSucc by cases b <;> rfl,
          eval_node_castSucc]
        exact ih.2.1 x b
      · induction v using Fin.lastCases with
        | last => simp [PartialAssignment.fill_of_eq_none hρ, ih.2.2]
        | cast u => simp [ih.2.2]

private theorem restrictAux_fst_eq_card_queriesIn [DecidableEq ι] [Fintype ι]
    (ρ : PartialAssignment ι) :
    ∀ {k : ℕ} (P : Nodes ι Bool k), (P.restrictAux ρ).1 = #(P.queriesIn ρ.free)
  | _, .empty => rfl
  | _, .node P (.sink _) =>
      (restrictAux_fst_eq_card_queriesIn ρ P).trans (card_queriesIn_node_sink ..).symm
  | _, .node P (.branch i _) => by
    have ih := restrictAux_fst_eq_card_queriesIn ρ P
    rw [card_queriesIn_node_branch]
    dsimp only [restrictAux]
    cases hρ : ρ i <;> simp [PartialAssignment.mem_free, hρ, ih]

/-- If a node table has no node querying coordinate `i`, then its evaluation is invariant under
updating coordinate `i`. -/
private theorem eval_update_of_card_queriesIn_zero [DecidableEq ι] :
    ∀ {k : ℕ} (P : Nodes ι α k) (i : ι),
      #(P.queriesIn {i}) = 0 → ∀ (x : ι → α) (a : α) (v : Fin k),
        P.eval (Function.update x i a) v = P.eval x v
  | _, .empty, _, _, _, _, v => v.elim0
  | _, .node P (.sink _), i, h0, x, a, v => by
    rw [card_queriesIn_node_sink] at h0
    induction v using Fin.lastCases with
    | last => simp
    | cast u => simp [eval_update_of_card_queriesIn_zero P i h0 x a u]
  | _, .node P (.branch j next), i, h0, x, a, v => by
    simp only [card_queriesIn_node_branch, mem_singleton] at h0
    have hji : j ≠ i := fun h => by subst h; simp at h0
    have hP0 : #(P.queriesIn {i}) = 0 := by simpa [hji] using h0
    induction v using Fin.lastCases with
    | last => simp [Function.update_of_ne hji, eval_update_of_card_queriesIn_zero P i hP0]
    | cast u => simp [eval_update_of_card_queriesIn_zero P i hP0]

end Nodes

/-- Number of query (`.branch`) nodes in `P`. -/
@[expose] def branchCount (P : BranchingProgram ι α) : ℕ := P.nodes.branchCount

/-- Indices of nodes in `P` that query a coordinate in `S`. -/
@[expose] def queriesIn [DecidableEq ι] (S : Finset ι) (P : BranchingProgram ι α) :
    Finset (Fin P.size) :=
  P.nodes.queriesIn S

theorem branchCount_le_size (P : BranchingProgram ι α) : P.branchCount ≤ P.size :=
  P.nodes.branchCount_le_size

theorem card_queriesIn_le_branchCount [DecidableEq ι] (S : Finset ι) (P : BranchingProgram ι α) :
    #(P.queriesIn S) ≤ P.branchCount :=
  P.nodes.card_queriesIn_le_branchCount S

theorem card_queriesIn_eq_sum [DecidableEq ι] (S : Finset ι) (P : BranchingProgram ι α) :
    #(P.queriesIn S) = ∑ i ∈ S, #(P.queriesIn {i}) :=
  P.nodes.card_queriesIn_eq_sum S

theorem branchCount_eq_sum_card_queriesIn [DecidableEq ι] [Fintype ι] (P : BranchingProgram ι α) :
    P.branchCount = ∑ i : ι, #(P.queriesIn {i}) :=
  P.nodes.branchCount_eq_sum_card_queriesIn

@[simp] theorem branchCount_rename (f : ι → κ) (P : BranchingProgram ι α) :
    (P.rename f).branchCount = P.branchCount :=
  P.nodes.branchCount_rename f

/-- Flipping coordinate polarities `s : ι → Bool` in `P`. -/
@[expose] def flipCoords (s : ι → Bool) (P : BranchingProgram ι Bool) :
    BranchingProgram ι Bool where
  nodes := P.nodes.flipCoords s
  start := P.start

@[simp] theorem eval_flipCoords (s : ι → Bool) (P : BranchingProgram ι Bool) (x : ι → Bool) :
    (P.flipCoords s).eval x = P.eval (fun i => x i ^^ s i) :=
  P.nodes.eval_flipCoords s x P.start

@[simp] theorem branchCount_flipCoords (s : ι → Bool) (P : BranchingProgram ι Bool) :
    (P.flipCoords s).branchCount = P.branchCount :=
  P.nodes.branchCount_flipCoords s

/-- Restricting a Boolean branching program `P` by an arbitrary partial assignment `ρ`, eliminating
every query node whose coordinate is fixed by `ρ` and merging all sinks into two canonical sinks. -/
def restrict (P : BranchingProgram ι Bool) (ρ : PartialAssignment ι) : BranchingProgram ι Bool :=
  let ⟨_, nodes, idx⟩ := P.nodes.restrictAux ρ
  { nodes := nodes, start := idx P.start }

/-- Restricting `P` by `ρ` evaluates on `ρ.fill x`. -/
@[simp] theorem eval_restrict (P : BranchingProgram ι Bool) (ρ : PartialAssignment ι)
    (x : ι → Bool) : (P.restrict ρ).eval x = P.eval (ρ.fill x) :=
  (P.nodes.restrictAux_spec ρ).2.2 x P.start

/-- Exact query-node elimination: only query nodes on free coordinates of `ρ` survive. -/
@[simp] theorem branchCount_restrict [DecidableEq ι] [Fintype ι]
    (P : BranchingProgram ι Bool) (ρ : PartialAssignment ι) :
    (P.restrict ρ).branchCount = #(P.queriesIn ρ.free) := by
  change (P.nodes.restrictAux ρ).2.1.branchCount = #(P.nodes.queriesIn ρ.free)
  rw [(P.nodes.restrictAux_spec ρ).1, P.nodes.restrictAux_fst_eq_card_queriesIn ρ]

/-- Exact size after restriction: surviving query nodes plus the two canonical sinks. -/
@[simp] theorem size_restrict [DecidableEq ι] [Fintype ι]
    (P : BranchingProgram ι Bool) (ρ : PartialAssignment ι) :
    (P.restrict ρ).size = #(P.queriesIn ρ.free) + 2 := by
  change (P.nodes.restrictAux ρ).1 + 2 = #(P.nodes.queriesIn ρ.free) + 2
  rw [P.nodes.restrictAux_fst_eq_card_queriesIn ρ]

/-- Every essential coordinate must be queried at least once by any branching program computing `f`.
-/
theorem one_le_card_queriesIn_of_essential [DecidableEq ι] {f : (ι → α) → Bool}
    {P : BranchingProgram ι α} (hP : P.eval = f) {i : ι} {x : ι → α} {a : α}
    (hdiff : f (Function.update x i a) ≠ f x) :
    1 ≤ #(P.queriesIn {i}) := by
  by_contra h
  exact hdiff <| hP ▸ P.nodes.eval_update_of_card_queriesIn_zero i
    (Nat.eq_zero_of_not_pos h) x a P.start

end BranchingProgram

end Cslib.BranchingPrograms
