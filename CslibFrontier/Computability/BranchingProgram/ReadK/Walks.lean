/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadK.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# DAG edges, syntactic walks, reachability variables, and greedy cutting

Exposes the DAG structure of a nondeterministic branching program `P : NBP ι α n` via outgoing
wires (`NBP.wiresAt`), indexed directed edges (`NBP.Edge`), and syntactic walks (`NBP.Walk`),
relating `P.routes`, `P.Accepts`, and `P.IsReadK` directly to source-to-target walks. On top of
syntactic reachability sets (`NBP.reachVars`), this module proves the Borodin–Razborov–Smolensky
greedy cutting lemma (`NBP.exists_greedyCut`) and the `< 4 * k ^ 2` cut-length and per-variable
frequency bounds (`NBP.greedyCut_length_and_freq`).

## Main definitions

* `Cslib.BranchingPrograms.NBP.Edge`, `Cslib.BranchingPrograms.NBP.Walk`: directed edges and
  syntactic walks in an `NBP`.
* `Cslib.BranchingPrograms.NBP.HasWalk`, `Cslib.BranchingPrograms.NBP.reachVars`: syntactic
  reachability and coordinates tested along some syntactic walk.
* `Cslib.BranchingPrograms.NBP.segStart`, `Cslib.BranchingPrograms.NBP.segEnd`,
  `Cslib.BranchingPrograms.NBP.cutNode`: segment endpoints and checkpoints along a cut sequence.

## Main results

* `Cslib.BranchingPrograms.NBP.mem_routes_iff_exists_walk`,
  `Cslib.BranchingPrograms.NBP.accepts_iff_exists_active_walk`,
  `Cslib.BranchingPrograms.NBP.isReadK_iff_walks`: route, acceptance, and read-`k` walk views.
* `Cslib.BranchingPrograms.NBP.card_filter_mem_reachVars_le`: every coordinate lies in at most `k`
  consecutive reachable intervals along a read-`k` chain.
* `Cslib.BranchingPrograms.NBP.exists_greedyCut`,
  `Cslib.BranchingPrograms.NBP.exists_active_walk_of_segments`,
  `Cslib.BranchingPrograms.NBP.greedyCut_length_and_freq`: greedy syntactic cutting and cut-count
  / variable-frequency bounds.

## References

* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
-/

public section

namespace Cslib.BranchingPrograms

open Finset
open scoped BigOperators

namespace NBP

section Walks

variable {ι α : Type*}

/-- Lift a wire to a program with one additional later node. -/
@[expose]
def Wire.liftSucc {n : ℕ} (w : Wire ι α n) : Wire ι α (n + 1) :=
  ⟨w.head.castSucc, w.label⟩

/-- The source (last) node of a nondeterministic branching program. -/
@[expose]
def sourceNode : {n : ℕ} → NBP ι α n → Fin n
  | _, target => 0
  | _, node (n := n) _ _ => Fin.last n

/-- The target (first) node of a nondeterministic branching program. -/
@[expose]
def targetNode : {n : ℕ} → NBP ι α n → Fin n
  | _, target => 0
  | _, node _ _ => 0

/-- The outgoing wires at node `v` of `P`, with heads lifted into `Fin n`. -/
@[expose]
def wiresAt : {n : ℕ} → NBP ι α n → Fin n → List (Wire ι α n)
  | _, target, _ => []
  | _, node P wires, v =>
    Fin.lastCases (wires.map Wire.liftSucc) (fun u => (P.wiresAt u).map Wire.liftSucc) v

theorem wiresAt_node_last {n : ℕ} (P : NBP ι α n) (wires : List (Wire ι α n)) :
    (P.node wires).wiresAt (Fin.last n) = wires.map Wire.liftSucc := by
  simp [wiresAt]

theorem wiresAt_node_castSucc {n : ℕ} (P : NBP ι α n) (wires : List (Wire ι α n))
    (u : Fin n) : (P.node wires).wiresAt u.castSucc = (P.wiresAt u).map Wire.liftSucc := by
  simp [wiresAt]

theorem sum_length_wiresAt :
    ∀ {n : ℕ} (P : NBP ι α n), ∑ v : Fin n, (P.wiresAt v).length = P.wireCount
  | _, target => by simp [wiresAt, wireCount]
  | _, node P wires => by
    rw [Fin.sum_univ_castSucc, wiresAt_node_last, List.length_map, wireCount]
    simp only [wiresAt_node_castSucc, List.length_map, sum_length_wiresAt P]

theorem head_lt_of_mem_wiresAt :
    ∀ {n : ℕ} (P : NBP ι α n) (v : Fin n) {w : Wire ι α n}, w ∈ P.wiresAt v → w.head < v
  | _, target, _, _, hw => by simp [wiresAt] at hw
  | _, node P wires, v, w, hw => by
    induction v using Fin.lastCases with
    | last =>
      rw [wiresAt_node_last, List.mem_map] at hw
      obtain ⟨w₀, _, rfl⟩ := hw
      exact w₀.head.is_lt
    | cast u =>
      rw [wiresAt_node_castSucc, List.mem_map] at hw
      obtain ⟨w₀, hw₀, rfl⟩ := hw
      exact head_lt_of_mem_wiresAt P u hw₀

/-- A directed edge (wire occurrence) in `P`: its tail node and index in `P.wiresAt`. -/
abbrev Edge {n : ℕ} (P : NBP ι α n) :=
  Σ v : Fin n, Fin (P.wiresAt v).length

/-- Tail (source) node of a directed edge in `P`. -/
@[expose]
def Edge.tail {n : ℕ} {P : NBP ι α n} (e : Edge P) : Fin n := e.1

/-- Underlying wire of a directed edge in `P`. -/
@[expose]
def Edge.wire {n : ℕ} {P : NBP ι α n} (e : Edge P) : Wire ι α n :=
  (P.wiresAt e.1)[e.2]

/-- Head (destination) node of a directed edge in `P`. -/
@[expose]
def Edge.head {n : ℕ} {P : NBP ι α n} (e : Edge P) : Fin n := e.wire.head

/-- Optional `(coordinate, value)` test label of a directed edge in `P`. -/
@[expose]
def Edge.label {n : ℕ} {P : NBP ι α n} (e : Edge P) : Option (ι × α) := e.wire.label

/-- Whether edge `e` is active on input `x`. -/
@[expose]
def Edge.on [DecidableEq α] {n : ℕ} {P : NBP ι α n} (e : Edge P) (x : ι → α) : Bool :=
  e.wire.on x

/-- Two inputs agreeing on the coordinate tested by edge `e` (if any) agree on `e.on`. -/
theorem Edge.on_eq_of_eq_on_label [DecidableEq α] {n : ℕ} {P : NBP ι α n} (e : Edge P)
    {x y : ι → α} (hxy : ∀ i a, e.label = some (i, a) → x i = y i) : e.on x = e.on y := by
  change e.wire.on x = e.wire.on y
  cases hl : e.wire.label with
  | none => simp [Wire.on, hl]
  | some p => simp [Wire.on, hl, hxy p.1 p.2 hl]

private theorem Edge.wire_mem_wiresAt {n : ℕ} {P : NBP ι α n} (e : Edge P) :
    e.wire ∈ P.wiresAt e.tail :=
  List.getElem_mem e.2.isLt

private theorem exists_edge_of_mem_wiresAt {n : ℕ} {P : NBP ι α n} {u : Fin n}
    {w : Wire ι α n} (hw : w ∈ P.wiresAt u) :
    ∃ e : Edge P, e.tail = u ∧ e.wire = w := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
  exact ⟨⟨u, ⟨i, hi⟩⟩, rfl, rfl⟩

theorem Edge.head_lt_tail {n : ℕ} {P : NBP ι α n} (e : Edge P) : e.head < e.tail :=
  head_lt_of_mem_wiresAt P e.1 e.wire_mem_wiresAt

theorem card_edge {n : ℕ} (P : NBP ι α n) : Fintype.card (Edge P) = P.wireCount := by
  simp only [Edge, Fintype.card_sigma, Fintype.card_fin, sum_length_wiresAt]

/-- A syntactic directed walk in `P` from `u` to `v`. -/
inductive Walk {n : ℕ} (P : NBP ι α n) : Fin n → Fin n → Type _
  /-- Empty walk at node `u`. -/
  | nil (u : Fin n) : Walk P u u
  /-- Prepend directed edge `e` from `u` to `w` onto a walk from `w` to `v`. -/
  | cons {u w v : Fin n} (e : Edge P) (ht : e.tail = u) (hh : e.head = w)
      (rest : Walk P w v) : Walk P u v

/-- Number of edges in a syntactic walk. -/
@[expose]
def Walk.length {n : ℕ} {P : NBP ι α n} : {u v : Fin n} → Walk P u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ rest => rest.length + 1

/-- Concatenate two syntactic walks with matching intermediate endpoint. -/
@[expose]
def Walk.append {n : ℕ} {P : NBP ι α n} :
    {u w v : Fin n} → Walk P u w → Walk P w v → Walk P u v
  | _, _, _, .nil _, π₂ => π₂
  | _, _, _, .cons e ht hh rest, π₂ => .cons e ht hh (rest.append π₂)

/-- Sequence of `(coordinate, value)` tests encountered along a walk. -/
@[expose]
def Walk.tests {n : ℕ} {P : NBP ι α n} : {u v : Fin n} → Walk P u v → List (ι × α)
  | _, _, .nil _ => []
  | _, _, .cons e _ _ rest => e.label.toList ++ rest.tests

theorem Walk.tests_append {n : ℕ} {P : NBP ι α n} {u w v : Fin n}
    (π₁ : Walk P u w) (π₂ : Walk P w v) :
    (π₁.append π₂).tests = π₁.tests ++ π₂.tests := by
  induction π₁ with
  | nil => rfl
  | cons e ht hh rest ih => simp [Walk.append, Walk.tests, ih]

/-- Whether every edge along walk `π` is active on input `x`. -/
@[expose]
def Walk.Active [DecidableEq α] {n : ℕ} {P : NBP ι α n} (x : ι → α) :
    {u v : Fin n} → Walk P u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons e _ _ rest => e.on x = true ∧ rest.Active x

theorem Walk.active_append [DecidableEq α] {n : ℕ} {P : NBP ι α n} (x : ι → α)
    {u w v : Fin n} (π₁ : Walk P u w) (π₂ : Walk P w v) :
    (π₁.append π₂).Active x ↔ π₁.Active x ∧ π₂.Active x := by
  induction π₁ with
  | nil => simp [Walk.append, Walk.Active]
  | cons e ht hh rest ih => simp [Walk.append, Walk.Active, ih, and_assoc]

theorem Walk.active_iff_all_tests [DecidableEq α] {n : ℕ} {P : NBP ι α n} (x : ι → α)
    {u v : Fin n} (π : Walk P u v) :
    π.Active x ↔ (π.tests.all fun p => decide (x p.1 = p.2)) = true := by
  induction π with
  | nil => simp [Walk.Active, Walk.tests]
  | cons e ht hh rest ih =>
    simp only [Walk.Active, Walk.tests, List.all_append, Bool.and_eq_true, ih]
    refine and_congr_left fun _ => ?_
    change e.wire.on x = true ↔ _
    cases h : e.wire.label <;> simp [Wire.on, Edge.label, h]

theorem Walk.le_of_walk {n : ℕ} {P : NBP ι α n} {u v : Fin n} (π : Walk P u v) :
    v ≤ u := by
  induction π with
  | nil => exact le_rfl
  | cons e ht hh rest ih =>
    exact ih.trans (le_of_lt (hh ▸ ht ▸ e.head_lt_tail))

theorem Walk.tests_eq_nil_of_eq {n : ℕ} {P : NBP ι α n} {u : Fin n} (π : Walk P u u) :
    π.tests = [] := by
  cases π with
  | nil => rfl
  | cons e ht hh rest =>
    have h1 := rest.le_of_walk
    have h2 : e.head < e.tail := e.head_lt_tail
    rw [ht, hh] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)

private theorem targetNode_node {n : ℕ} (P : NBP ι α n) (wires : List (Wire ι α n)) :
    (P.node wires).targetNode = P.targetNode.castSucc := by
  cases P <;> rfl

private theorem Walk.exists_liftNode {n : ℕ} {P : NBP ι α n} (wires : List (Wire ι α n))
    {u v : Fin n} (π : Walk P u v) :
    ∃ π' : Walk (P.node wires) u.castSucc v.castSucc, π'.tests = π.tests := by
  induction π with
  | nil u => exact ⟨.nil u.castSucc, rfl⟩
  | cons e ht hh rest ih =>
    obtain ⟨π', hπ'⟩ := ih
    have hw : e.wire.liftSucc ∈ (P.node wires).wiresAt e.tail.castSucc := by
      rw [wiresAt_node_castSucc]
      exact List.mem_map_of_mem e.wire_mem_wiresAt
    obtain ⟨e', ht', hweq⟩ := exists_edge_of_mem_wiresAt hw
    refine ⟨.cons e' (ht'.trans (congrArg Fin.castSucc ht))
      ((congrArg Wire.head hweq).trans (congrArg Fin.castSucc hh)) π', ?_⟩
    simp [Walk.tests, Edge.label, hweq, Wire.liftSucc, hπ']

private theorem Walk.cast_of_castSucc {n : ℕ} {P : NBP ι α n} (wires : List (Wire ι α n)) :
    ∀ {u v : Fin n} (π : Walk (P.node wires) u.castSucc v.castSucc),
      ∃ π₀ : Walk P u v, π₀.tests = π.tests := by
  intro u v π
  generalize hu : u.castSucc = u' at π
  generalize hv : v.castSucc = v' at π
  induction π generalizing u v with
  | nil _ =>
    obtain rfl := Fin.castSucc_injective n (hu.trans hv.symm)
    exact ⟨.nil u, rfl⟩
  | cons e ht hh rest ih =>
    have hw := e.wire_mem_wiresAt
    rw [ht, ← hu, wiresAt_node_castSucc, List.mem_map] at hw
    obtain ⟨w₀, hw₀, hweq⟩ := hw
    obtain ⟨e₀, ht₀, hw₀eq⟩ := exists_edge_of_mem_wiresAt hw₀
    have hhead : e₀.head.castSucc = _ :=
      (congrArg (fun w => w.head.castSucc) hw₀eq).trans ((congrArg Wire.head hweq).trans hh)
    obtain ⟨π₀, hπ₀⟩ := ih hhead hv
    refine ⟨.cons e₀ ht₀ rfl π₀, ?_⟩
    simp [Walk.tests, Edge.label, ← hweq, ← hw₀eq, Wire.liftSucc, hπ₀]

private theorem mem_tests_iff_exists_walk :
    ∀ {n : ℕ} (P : NBP ι α n) (u : Fin n) (l : List (ι × α)),
      l ∈ P.tests u ↔ ∃ π : Walk P u P.targetNode, π.tests = l
  | _, target, u, l => by
    obtain rfl : u = 0 := Subsingleton.elim u 0
    simp only [tests, List.mem_singleton, targetNode]
    exact ⟨fun h => ⟨.nil 0, h.symm⟩, fun ⟨π, h⟩ => h ▸ π.tests_eq_nil_of_eq⟩
  | _, node (n := n) P wires, u, l => by
    induction u using Fin.lastCases with
    | cast u =>
      rw [tests_node_castSucc, mem_tests_iff_exists_walk P u l, targetNode_node]
      exact ⟨fun ⟨π, h⟩ => let ⟨π', h'⟩ := π.exists_liftNode wires; ⟨π', h'.trans h⟩,
        fun ⟨π, h⟩ => let ⟨π₀, h₀⟩ := Walk.cast_of_castSucc wires π; ⟨π₀, h₀.trans h⟩⟩
    | last =>
      rw [tests_node_last, List.mem_flatMap, targetNode_node]
      constructor
      · rintro ⟨w, hw, hl⟩
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
        obtain ⟨π', hπ'⟩ := (mem_tests_iff_exists_walk P w.head l').mp hl'
        obtain ⟨πL, hπL⟩ := π'.exists_liftNode wires
        obtain ⟨e, ht, hweq⟩ := exists_edge_of_mem_wiresAt
          (wiresAt_node_last P wires ▸ List.mem_map_of_mem hw)
        refine ⟨.cons e ht (congrArg Wire.head hweq) πL, ?_⟩
        simp [Walk.tests, Edge.label, hweq, Wire.liftSucc, hπL, hπ']
      · rintro ⟨π, rfl⟩
        generalize hu : (Fin.last n : Fin (n + 1)) = u' at π
        generalize hv : P.targetNode.castSucc = v' at π
        cases π with
        | nil => exact absurd (hv.trans hu.symm) (Fin.castSucc_ne_last _)
        | cons e ht hh rest =>
          have hw := e.wire_mem_wiresAt
          rw [ht, ← hu, wiresAt_node_last, List.mem_map] at hw
          obtain ⟨w, hw, hweq⟩ := hw
          have hhead : w.head.castSucc = _ := (congrArg Wire.head hweq).trans hh
          obtain ⟨π₀, hπ₀⟩ := Walk.cast_of_castSucc wires (hv ▸ hhead ▸ rest)
          refine ⟨w, hw, List.mem_map.mpr
            ⟨π₀.tests, (mem_tests_iff_exists_walk P _ _).mpr ⟨π₀, rfl⟩, ?_⟩⟩
          have hrest : (hv ▸ hhead ▸ rest).tests = rest.tests := by
            subst hv
            cases hhead
            rfl
          simp [Walk.tests, Edge.label, ← hweq, Wire.liftSucc, hπ₀, hrest]

theorem mem_routes_iff_exists_walk {n : ℕ} (P : NBP ι α n) (l : List (ι × α)) :
    l ∈ P.routes ↔ ∃ π : Walk P P.sourceNode P.targetNode, π.tests = l := by
  cases P with
  | target =>
    simpa [routes, tests, sourceNode, targetNode] using
      mem_tests_iff_exists_walk (target : NBP ι α 1) 0 l
  | node P wires =>
    rw [routes_node]
    exact mem_tests_iff_exists_walk (P.node wires) (Fin.last _) l

theorem accepts_iff_exists_active_walk [DecidableEq α] {n : ℕ}
    (P : NBP ι α n) (x : ι → α) :
    P.Accepts x ↔ ∃ π : Walk P P.sourceNode P.targetNode, π.Active x := by
  rw [Accepts, pathCount_eq_countP, ne_eq, List.countP_eq_zero]
  push Not
  constructor
  · rintro ⟨l, hl, hall⟩
    obtain ⟨π, rfl⟩ := (mem_routes_iff_exists_walk P l).mp hl
    exact ⟨π, (π.active_iff_all_tests x).mpr hall⟩
  · rintro ⟨π, hπ⟩
    exact ⟨π.tests, (mem_routes_iff_exists_walk P _).mpr ⟨π, rfl⟩,
      (π.active_iff_all_tests x).mp hπ⟩

theorem isReadK_iff_walks [DecidableEq ι] {k n : ℕ} (P : NBP ι α n) :
    P.IsReadK k ↔
      ∀ π : Walk P P.sourceNode P.targetNode, ∀ i : ι, (π.tests.map Prod.fst).count i ≤ k := by
  constructor
  · intro h π i
    exact h π.tests ((mem_routes_iff_exists_walk P _).mpr ⟨π, rfl⟩) i
  · intro h l hl i
    obtain ⟨π, rfl⟩ := (mem_routes_iff_exists_walk P l).mp hl
    exact h π i

/-- Syntactic reachability from `u` to `v` in `P`. -/
@[expose]
def HasWalk {n : ℕ} (P : NBP ι α n) (u v : Fin n) : Prop :=
  Nonempty (Walk P u v)

open scoped Classical in
/-- The set of coordinates tested on *some* syntactic walk in `P` from `u` to `v`. -/
@[expose]
noncomputable def reachVars {m n : ℕ} (P : NBP (Fin m) α n) (u v : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun i => ∃ π : Walk P u v, i ∈ π.tests.map Prod.fst

theorem mem_reachVars {m n : ℕ} (P : NBP (Fin m) α n) {u v : Fin n} {i : Fin m} :
    i ∈ P.reachVars u v ↔ ∃ π : Walk P u v, i ∈ π.tests.map Prod.fst := by
  classical
  simp only [reachVars, mem_filter, mem_univ, true_and]

/-- Two inputs agreeing on `P.reachVars u v` agree on the activity of every walk from `u` to `v`. -/
theorem Walk.active_iff_of_eq_on_reachVars [DecidableEq α] {m n : ℕ} {P : NBP (Fin m) α n}
    {u v : Fin n} (π : Walk P u v) {x y : Fin m → α}
    (hxy : ∀ i ∈ P.reachVars u v, x i = y i) : π.Active x ↔ π.Active y := by
  rw [π.active_iff_all_tests x, π.active_iff_all_tests y]
  simp only [List.all_eq_true]
  refine forall₂_congr fun p hp => ?_
  rw [hxy p.1 ((mem_reachVars P).mpr ⟨π, List.mem_map_of_mem hp⟩)]

theorem reachVars_self {m n : ℕ} (P : NBP (Fin m) α n) (u : Fin n) :
    P.reachVars u u = ∅ := by
  ext i
  simp only [mem_reachVars, notMem_empty, iff_false, not_exists]
  intro π
  rw [π.tests_eq_nil_of_eq]
  simp

theorem reachVars_subset_of_hasWalk_right {m n : ℕ} (P : NBP (Fin m) α n)
    {u w v : Fin n} (hwv : P.HasWalk w v) : P.reachVars u w ⊆ P.reachVars u v := by
  obtain ⟨π₂⟩ := hwv
  intro i hi
  obtain ⟨π₁, hπ₁⟩ := (mem_reachVars P).mp hi
  refine (mem_reachVars P).mpr ⟨π₁.append π₂, ?_⟩
  rw [Walk.tests_append, List.map_append]
  exact List.mem_append_left _ hπ₁

/-- Along any syntactic chain of reachable nodes in a read-`k` NBP, every coordinate lies in the
reachability set of at most `k` consecutive segments. -/
theorem card_filter_mem_reachVars_le {m n k q : ℕ} (P : NBP (Fin m) α n)
    (hread : P.IsReadK k) (v : Fin (q + 1) → Fin n)
    (hsrc : P.HasWalk P.sourceNode (v 0))
    (htgt : P.HasWalk (v (Fin.last q)) P.targetNode)
    (hstep : ∀ a : Fin q, P.HasWalk (v a.castSucc) (v a.succ)) (i : Fin m) :
    #{a : Fin q | i ∈ P.reachVars (v a.castSucc) (v a.succ)} ≤ k := by
  classical
  have hchain : ∀ (r : ℕ) (w : Fin (r + 1) → Fin n),
      (∀ a : Fin r, P.HasWalk (w a.castSucc) (w a.succ)) →
      ∃ π : Walk P (w 0) (w (Fin.last r)),
        #{a : Fin r | i ∈ P.reachVars (w a.castSucc) (w a.succ)} ≤
          (π.tests.map Prod.fst).count i := by
    intro r
    induction r with
    | zero => intro w _; exact ⟨.nil _, by simp⟩
    | succ r ih =>
      intro w hw
      obtain ⟨π₁, hπ₁⟩ := ih (fun j => w j.castSucc) (fun a => hw a.castSucc)
      have hseg : ∃ π₂ : Walk P (w (Fin.last r).castSucc) (w (Fin.last (r + 1))),
          (if i ∈ P.reachVars (w (Fin.last r).castSucc) (w (Fin.last (r + 1))) then 1 else 0) ≤
            (π₂.tests.map Prod.fst).count i := by
        by_cases hi : i ∈ P.reachVars (w (Fin.last r).castSucc) (w (Fin.last (r + 1)))
        · obtain ⟨π₂, hπ₂⟩ := (mem_reachVars P).mp hi
          exact ⟨π₂, ite_eq_left hi ▸ List.count_pos_iff.mpr hπ₂⟩
        · obtain ⟨π₂⟩ := hw (Fin.last r)
          exact ⟨π₂, ite_eq_right hi ▸ Nat.zero_le _⟩
      obtain ⟨π₂, hπ₂⟩ := hseg
      change Walk P (w 0) _ at π₁
      change _ ≤ (π₁.tests.map Prod.fst).count i at hπ₁
      refine ⟨π₁.append π₂, ?_⟩
      rw [Walk.tests_append, List.map_append, List.count_append, card_filter,
        Fin.sum_univ_castSucc]
      rw [card_filter] at hπ₁
      simpa only [Fin.succ_last, Fin.succ_castSucc, Nat.succ_eq_add_one] using
        Nat.add_le_add hπ₁ hπ₂
  obtain ⟨πmid, hπmid⟩ := hchain q v hstep
  obtain ⟨πsrc⟩ := hsrc
  obtain ⟨πtgt⟩ := htgt
  have hfull := (isReadK_iff_walks P).mp hread ((πsrc.append πmid).append πtgt) i
  rw [Walk.tests_append, Walk.tests_append, List.map_append, List.map_append,
    List.count_append, List.count_append] at hfull
  omega

/-! ### Greedy walk cutting -/

/-- Find the first edge along a walk from `u` to `v` (starting from checkpoint `u₀`) where
`#(P.reachVars u₀ ·)` crosses `d`. -/
private theorem exists_first_cut_edge [DecidableEq α] {m n : ℕ} (P : NBP (Fin m) α n) (d : ℕ)
    {u₀ u v : Fin n} (π : Walk P u v) (h0 : P.HasWalk u₀ u)
    (hle : #(P.reachVars u₀ u) ≤ d) (hgt : d < #(P.reachVars u₀ v)) :
    ∃ (e : Edge P) (π₁ : Walk P u e.tail) (π₂ : Walk P e.head v),
      π₂.length < π.length ∧
      #(P.reachVars u₀ e.tail) ≤ d ∧
      d < #(P.reachVars u₀ e.head) ∧
      (∀ x : Fin m → α, π.Active x → π₁.Active x ∧ e.on x = true ∧ π₂.Active x) := by
  induction π with
  | nil u => exact absurd hgt (not_lt.mpr hle)
  | cons e ht hh rest ih =>
    subst ht hh
    by_cases hw : #(P.reachVars u₀ e.head) ≤ d
    · obtain ⟨π₀⟩ := h0
      obtain ⟨e', π₁', π₂', hlen, hle', hgt', hact⟩ :=
        ih ⟨π₀.append (.cons e rfl rfl (.nil e.head))⟩ hw hgt
      refine ⟨e', .cons e rfl rfl π₁', π₂', Nat.lt_succ_of_lt hlen, hle', hgt',
        fun x ⟨he, hr⟩ => ?_⟩
      obtain ⟨h1, he', h2⟩ := hact x hr
      exact ⟨⟨he, h1⟩, he', h2⟩
    · exact ⟨e, .nil e.tail, rest, Nat.lt_succ_self _, hle, not_le.mp hw,
        fun _ ⟨he, hr⟩ => ⟨trivial, he, hr⟩⟩

/-- Start node of segment `a : Fin (edges.length + 1)` determined by a cut sequence `edges`
between `u` and `v`. -/
@[expose]
def segStart {n : ℕ} {P : NBP ι α n} (u : Fin n) (edges : List (Edge P))
    (a : Fin (edges.length + 1)) : Fin n :=
  if h : a.val = 0 then u else (edges[a.val - 1]'(by omega)).head

/-- End node of segment `a : Fin (edges.length + 1)` determined by a cut sequence `edges`
between `u` and `v`. -/
@[expose]
def segEnd {n : ℕ} {P : NBP ι α n} (v : Fin n) (edges : List (Edge P))
    (a : Fin (edges.length + 1)) : Fin n :=
  if h : a.val < edges.length then (edges[a.val]'h).tail else v

/-- Checkpoint node `a : Fin (edges.length + 2)` along a cut sequence `edges`:
`u`, then `edges[0].head`, ..., `edges[q-1].head`, then `v`. -/
@[expose]
def cutNode {n : ℕ} {P : NBP ι α n} (u v : Fin n) (edges : List (Edge P))
    (a : Fin (edges.length + 2)) : Fin n :=
  if h0 : a.val = 0 then u
  else if h1 : a.val ≤ edges.length then (edges[a.val - 1]'(by omega)).head
  else v

theorem segStart_cons_zero {n : ℕ} {P : NBP ι α n} (u : Fin n) (e : Edge P)
    (edges : List (Edge P)) : segStart u (e :: edges) 0 = u := by
  simp [segStart]

theorem segStart_cons_succ {n : ℕ} {P : NBP ι α n} (u : Fin n) (e : Edge P)
    (edges : List (Edge P)) (a : Fin (edges.length + 1)) :
    segStart u (e :: edges) a.succ = segStart e.head edges a := by
  cases a using Fin.cases with
  | zero => simp [segStart]
  | succ b => simp [segStart]

theorem segEnd_cons_zero {n : ℕ} {P : NBP ι α n} (v : Fin n) (e : Edge P)
    (edges : List (Edge P)) : segEnd v (e :: edges) 0 = e.tail := by
  simp [segEnd]

theorem segEnd_cons_succ {n : ℕ} {P : NBP ι α n} (v : Fin n) (e : Edge P)
    (edges : List (Edge P)) (a : Fin (edges.length + 1)) :
    segEnd v (e :: edges) a.succ = segEnd v edges a := by
  simp only [segEnd, Fin.val_succ, List.length_cons, Nat.add_lt_add_iff_right]
  split_ifs with h <;> rfl

private theorem cutNode_zero {n : ℕ} {P : NBP ι α n} (u v : Fin n)
    (edges : List (Edge P)) : cutNode u v edges 0 = u := by
  simp [cutNode]

private theorem cutNode_last {n : ℕ} {P : NBP ι α n} (u v : Fin n)
    (edges : List (Edge P)) : cutNode u v edges (Fin.last (edges.length + 1)) = v := by
  simp [cutNode]

private theorem cutNode_castSucc {n : ℕ} {P : NBP ι α n} (u v : Fin n)
    (edges : List (Edge P)) (a : Fin (edges.length + 1)) :
    cutNode u v edges a.castSucc = segStart u edges a := by
  simp only [cutNode, segStart, Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

private theorem cutNode_succ {n : ℕ} {P : NBP ι α n} (u v : Fin n) (edges : List (Edge P))
    (a : Fin (edges.length + 1)) :
    cutNode u v edges a.succ =
      if ha : a.val < edges.length then (edges[a.val]'ha).head else v := by
  simp only [cutNode, Fin.val_succ, Nat.succ_ne_zero, dite_false]
  split_ifs <;> first | rfl | omega

/-- Any walk from `u` to `v` can be greedily cut into segments each having `≤ d` reachable
variables, separated by transition edges each crossing `d` from the previous checkpoint. -/
theorem exists_greedyCut [DecidableEq α] {m n : ℕ} (P : NBP (Fin m) α n) (d : ℕ) :
    ∀ (L : ℕ) {u v : Fin n} (π : Walk P u v), π.length ≤ L →
      ∃ edges : List (Edge P),
        (∀ a : Fin (edges.length + 1),
          #(P.reachVars (segStart u edges a) (segEnd v edges a)) ≤ d) ∧
        (∀ a : Fin edges.length,
          d < #(P.reachVars (segStart u edges a.castSucc) (edges[a.val]).head)) ∧
        (∀ a : Fin (edges.length + 1),
          P.HasWalk (segStart u edges a) (segEnd v edges a)) ∧
        (∀ x : Fin m → α, π.Active x →
          (∀ e ∈ edges, e.on x = true) ∧
          (∀ a : Fin (edges.length + 1),
            ∃ σ : Walk P (segStart u edges a) (segEnd v edges a), σ.Active x)) := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro u v π hL
    by_cases huv : #(P.reachVars u v) ≤ d
    · refine ⟨[], ?_, fun a => a.elim0, ?_, ?_⟩
      · intro a
        rw [Fin.eq_zero a]
        simpa [segStart, segEnd] using huv
      · intro a
        rw [Fin.eq_zero a]
        exact ⟨π⟩
      · intro x hx
        refine ⟨by simp, fun a => ?_⟩
        rw [Fin.eq_zero a]
        exact ⟨π, hx⟩
    · obtain ⟨e, π₁, π₂, hlen, hle, hgt, hact⟩ :=
        exists_first_cut_edge P d π ⟨.nil u⟩ (by simp [reachVars_self]) (not_le.mp huv)
      obtain ⟨edges, hseg, hcross, hwalk, hactive⟩ := ih π₂.length (by omega) π₂ le_rfl
      refine ⟨e :: edges, ?_, ?_, ?_, ?_⟩
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStart_cons_zero, segEnd_cons_zero] using hle
        | succ b => simpa [segStart_cons_succ, segEnd_cons_succ] using hseg b
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStart_cons_zero] using hgt
        | succ b => simpa [segStart_cons_succ] using hcross b
      · intro a
        cases a using Fin.cases with
        | zero => simpa [segStart_cons_zero, segEnd_cons_zero] using ⟨π₁⟩
        | succ b => simpa [segStart_cons_succ, segEnd_cons_succ] using hwalk b
      · intro x hx
        obtain ⟨h1, he, h2⟩ := hact x hx
        obtain ⟨hedges, hsegs⟩ := hactive x h2
        refine ⟨fun e' he' => (List.mem_cons.mp he').elim (· ▸ he) (hedges e'), fun a => ?_⟩
        cases a using Fin.cases with
        | zero =>
          rw [segStart_cons_zero, segEnd_cons_zero]
          exact ⟨π₁, h1⟩
        | succ b =>
          rw [segStart_cons_succ, segEnd_cons_succ]
          exact hsegs b

/-- Soundness of segment-and-transition reconstruction: if every transition edge in `edges` is
active on `x` and every segment has an active walk on `x`, then `u` has an active walk to `v`
on `x`. -/
theorem exists_active_walk_of_segments [DecidableEq α] {n : ℕ} (P : NBP ι α n)
    (x : ι → α) :
    ∀ (edges : List (Edge P)) (u v : Fin n),
      (∀ e ∈ edges, e.on x = true) →
      (∀ a : Fin (edges.length + 1),
        ∃ σ : Walk P (segStart u edges a) (segEnd v edges a), σ.Active x) →
      ∃ π : Walk P u v, π.Active x
  | [], u, v, _, hseg => by
    simpa [segStart, segEnd] using hseg 0
  | e :: edges, u, v, hedges, hseg => by
    have h0 := hseg 0
    rw [segStart_cons_zero, segEnd_cons_zero] at h0
    obtain ⟨σ₀, hσ₀⟩ := h0
    obtain ⟨πrest, hπrest⟩ := exists_active_walk_of_segments P x edges e.head v
      (fun e' he' => hedges e' (List.mem_cons_of_mem e he'))
      (fun b => by
        have hb := hseg b.succ
        rwa [segStart_cons_succ, segEnd_cons_succ] at hb)
    exact ⟨σ₀.append (.cons e rfl rfl πrest),
      (σ₀.active_append x _).mpr ⟨hσ₀, hedges e (List.mem_cons_self ..), hπrest⟩⟩

/-- A syntactic read-`k` greedy cut sequence has length strictly less than `4 * k ^ 2` and every
variable appears in at most `k` segments. -/
theorem greedyCut_length_and_freq {m n k : ℕ} (P : NBP (Fin m) α n)
    (hk : 1 ≤ k) (hread : P.IsReadK k) (edges : List (Edge P))
    (hcross : ∀ a : Fin edges.length,
      m / (4 * k) < #(P.reachVars (segStart P.sourceNode edges a.castSucc) (edges[a.val]).head))
    (hwalk : ∀ a : Fin (edges.length + 1),
      P.HasWalk (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)) :
    edges.length < 4 * k ^ 2 ∧
    (∀ i : Fin m,
      #{a : Fin (edges.length + 1) |
        i ∈ P.reachVars (segStart P.sourceNode edges a) (segEnd P.targetNode edges a)} ≤ k) := by
  classical
  let cn := cutNode P.sourceNode P.targetNode edges
  have hbridge (a : Fin (edges.length + 1)) :
      P.HasWalk (segEnd P.targetNode edges a) (cn a.succ) := by
    simp only [cn, cutNode_succ, segEnd]
    split_ifs with ha
    · exact ⟨.cons (edges[a.val]'ha) rfl rfl (.nil _)⟩
    · exact ⟨.nil _⟩
  have hfreq_all : ∀ i : Fin m,
      #{a : Fin (edges.length + 1) | i ∈ P.reachVars (cn a.castSucc) (cn a.succ)} ≤ k :=
    card_filter_mem_reachVars_le P hread cn
      ((cutNode_zero P.sourceNode P.targetNode edges).symm ▸ ⟨.nil _⟩ :
        P.HasWalk P.sourceNode (cutNode _ _ _ 0))
      ((cutNode_last P.sourceNode P.targetNode edges).symm ▸ ⟨.nil _⟩ :
        P.HasWalk (cutNode _ _ _ (Fin.last _)) P.targetNode)
      (fun a => by
        rw [show cn a.castSucc = segStart P.sourceNode edges a from cutNode_castSucc _ _ _ a]
        obtain ⟨σ⟩ := hwalk a
        obtain ⟨τ⟩ := hbridge a
        exact ⟨σ.append τ⟩)
  refine ⟨?_, fun i => (card_le_card fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [show cn a.castSucc = segStart P.sourceNode edges a from cutNode_castSucc _ _ _ a]
    exact P.reachVars_subset_of_hasWalk_right (hbridge a) ha).trans (hfreq_all i)⟩
  set d := m / (4 * k)
  have hbound : edges.length * (d + 1) ≤ m * k := by
    calc edges.length * (d + 1)
        = ∑ _a : Fin edges.length, (d + 1) := by simp
      _ ≤ ∑ a : Fin edges.length, #(P.reachVars (cn a.castSucc.castSucc) (cn a.castSucc.succ)) :=
          sum_le_sum fun a _ => by
            simp only [cn, cutNode_castSucc, cutNode_succ, Fin.val_castSucc, dite_eq_left a.isLt]
            exact hcross a
      _ ≤ ∑ a : Fin (edges.length + 1), #(P.reachVars (cn a.castSucc) (cn a.succ)) := by
          rw [Fin.sum_univ_castSucc]
          exact Nat.le_add_right _ _
      _ = ∑ a : Fin (edges.length + 1),
            ∑ i : Fin m, if i ∈ P.reachVars (cn a.castSucc) (cn a.succ) then 1 else 0 := by simp
      _ = ∑ i : Fin m, #{a : Fin (edges.length + 1) |
            i ∈ P.reachVars (cn a.castSucc) (cn a.succ)} := by
          rw [Finset.sum_comm]
          simp only [← card_filter]
      _ ≤ ∑ _i : Fin m, k := sum_le_sum fun i _ => hfreq_all i
      _ = m * k := by simp
  have hlt : m < 4 * k * (d + 1) := Nat.lt_mul_div_succ m (by omega)
  have hlt2 : m * k < 4 * k ^ 2 * (d + 1) := by
    have := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < k)
    nlinarith
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hbound hlt2)

end Walks

end NBP

end Cslib.BranchingPrograms
