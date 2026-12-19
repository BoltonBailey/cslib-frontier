/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Approximation.LabelCover
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Label propagation for satisfiable unique games: definitions and soundness

This module defines the executable label-propagation algorithm
`Cslib.Complexity.UniqueGames.Propagation.solve` [Khot, Section 2.4][Khot2010], its search state
and termination potentials, unconditional soundness (`solve_sound`), and basic slot, `push`,
`prune`, `adj`, and `preimage` lemmas. Splitting these definitions from the completeness proof in
`CslibFrontier.Computability.PCP.Approximation.UniqueGames.Propagation` lets the Word-RAM
analysis (`PropagationTime`) compile in parallel with completeness.

## Main definitions

* `Cslib.Complexity.UniqueGames.Propagation.slots`, `State`, `push`, `adj`, `freeze`, `start`,
  `init`, `preimage`, `extend`, `prune`, `visit`, `scan`, `settle`, `step`, `run`, `labelling`,
  `check`, `solve`: the executable label-propagation algorithm and its state.
* `Cslib.Complexity.UniqueGames.Propagation.State.unvisited`, `State.potential`, `State.wpot`:
  search-termination and weighted-amortization potentials.

## Main results

* `Cslib.Complexity.UniqueGames.Propagation.check_eq_true_iff`, `solve_sound`: unconditional
  soundness of `solve`.
* `Cslib.Complexity.UniqueGames.Propagation.src_lt_slots`, `dst_lt_slots`, `vertices_le_slots`,
  `slots_eq_vertices`: slot bounds.
* `Cslib.Complexity.UniqueGames.Propagation.unvisited_push`, `mem_unvisited`, `potential_push`,
  `potential_prune`, `preimage_apply`: elementary state and preimage identities.

## References

* [S. Khot, *On the Unique Games Conjecture*, Section 2.4][Khot2010]
* [S. Khot, *On the power of unique 2-prover 1-round games*][Khot2002]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

public section

namespace Cslib.Complexity.UniqueGames.Propagation

open Cslib.PCP Cslib.PCP.Encoded

/-! ## The algorithm -/

section Algorithm

variable {α : Type}

/-- The number of vertex slots used by the algorithm: the declared vertex count, enlarged to
cover every endpoint, so that edges outside the declared range are still handled. -/
@[expose] def slots {C : Type} (g : Graph C) : ℕ :=
  g.edges.foldl (fun n e => max n (max e.src e.dst + 1)) g.vertices

/-- The state of the search. -/
structure State (α : Type) where
  /-- For each slot, `none` if unvisited, or the table sending each guess for the label of the
  current seed to the label it forces at that slot (a constant table once the component is
  settled). -/
  table : List (Option (α → α))
  /-- The guesses for the current seed's label that no edge has refuted yet. -/
  cand : α → Bool
  /-- The visited slots whose incident edges remain to be processed. -/
  stack : List ℕ
  /-- The processed slots of the current component. -/
  comp : List ℕ

namespace State

/-- The table stored at slot `v`. -/
@[expose] def get (S : State α) (v : ℕ) : Option (α → α) := S.table.getD v none

end State

/-- Store the table `f` at slot `w` and push `w` onto the stack. -/
@[expose] def push (S : State α) (w : ℕ) (f : α → α) : State α :=
  { S with table := S.table.set w (some f), stack := w :: S.stack }

/-- Whether `v` is an endpoint of `e`. -/
@[expose] def incident (v : ℕ) (e : Edge (α → α)) : Bool :=
  e.src == v || e.dst == v

/-- The edges incident to `v`, in order. -/
@[expose] def adj (g : Graph (α → α)) (v : ℕ) : List (Edge (α → α)) :=
  g.edges.filter (incident v)

/-- Fix the guess `c`: a stored table becomes the constant table of its value at `c`. -/
@[expose] def freeze (c : α) (o : Option (α → α)) : Option (α → α) :=
  o.map fun f _ => f c

/-- Start a new component at the seed `s`: its table is the identity, every guess is a
candidate and the stack holds `s`. -/
@[expose] def start (S : State α) (s : ℕ) : State α :=
  { table := S.table.set s (some id), cand := fun _ => true, stack := [s], comp := [] }

/-- The initial state: every slot unvisited. -/
@[expose] def init (g : Graph (α → α)) : State α :=
  { table := List.replicate (slots g) none, cand := fun _ => true, stack := [], comp := [] }

variable [DecidableEq α]

/-- The inverse of a table `π` on the labels in `labels`: the first `a ∈ labels` with
`π a = b`, or `b` if there is none. -/
@[expose] def preimage (labels : List α) (π : α → α) (b : α) : α :=
  (labels.find? fun a => decide (π a = b)).getD b

/-- Propagate along `e` when exactly one endpoint is visited. -/
@[expose] def extend (labels : List α) (S : State α) (e : Edge (α → α)) : State α :=
  match S.get e.src, S.get e.dst with
  | some f, none => push S e.dst (e.constraint ∘ f)
  | none, some h => push S e.src (preimage labels e.constraint ∘ h)
  | _, _ => S

/-- Remove the guesses that violate `e` when both endpoints are visited. -/
@[expose] def prune (S : State α) (e : Edge (α → α)) : State α :=
  match S.get e.src, S.get e.dst with
  | some f, some h => { S with cand := fun a => S.cand a && decide (e.constraint (f a) = h a) }
  | _, _ => S

/-- Process an edge: propagate along it, then prune by it. -/
@[expose] def visit (labels : List α) (S : State α) (e : Edge (α → α)) : State α :=
  prune (extend labels S e) e

/-- Pop a slot from the stack and process its incident edges. -/
@[expose] def scan (labels : List α) (g : Graph (α → α)) (S : State α) : State α :=
  match S.stack with
  | [] => S
  | u :: rest =>
      (adj g u).foldl (visit labels) { S with stack := rest, comp := u :: S.comp }

/-- Settle an exhausted component: fix the first surviving guess and freeze the tables of the
component's slots. -/
@[expose] def settle [Inhabited α] (labels : List α) (S : State α) : State α :=
  { S with
    table := S.comp.foldl
      (fun t v => t.set v (freeze ((labels.find? S.cand).getD default) (t.getD v none))) S.table
    comp := [] }

/-- Process the first endpoint of an edge: if it is unvisited, explore its component from it
(`slots g` pops suffice) and settle the component. -/
@[expose] def step [Inhabited α] (labels : List α) (g : Graph (α → α)) (S : State α)
    (e : Edge (α → α)) : State α :=
  match S.get e.src with
  | some _ => S
  | none => settle labels ((scan labels g)^[slots g] (start S e.src))

/-- Run the search over the first endpoints of all edges. -/
@[expose] def run [Inhabited α] (labels : List α) (g : Graph (α → α)) : State α :=
  g.edges.foldl (step labels g) (init g)

/-- The labelling extracted from the search; vertices on no edge get `default`. -/
@[expose] def labelling [Inhabited α] (labels : List α) (g : Graph (α → α)) (v : ℕ) : α :=
  ((run labels g).get v).elim default fun f => f default

/-- Check a labelling against every edge. -/
@[expose] def check (g : Graph (α → α)) (σ : ℕ → α) : Bool :=
  g.edges.all fun e => decide (e.constraint (σ e.src) = σ e.dst)

/-- **Label propagation** [Khot, Section 2.4][Khot2010]: the extracted labelling if it satisfies
every edge, and `none` otherwise. -/
@[expose] def solve [Inhabited α] (labels : List α) (g : Graph (α → α)) : Option (ℕ → α) :=
  if check g (labelling labels g) then some (labelling labels g) else none

end Algorithm

/-! ## Soundness -/

section Soundness

variable {α : Type} [DecidableEq α]

/-- `check` decides whether a labelling satisfies every edge. -/
theorem check_eq_true_iff (g : Graph (α → α)) (σ : ℕ → α) :
    check g σ = true ↔ ∀ i, (g.toGraph permutationEval).Satisfies σ i := by
  simp only [check, List.all_eq_true, decide_eq_true_eq, ConstraintGraph.Satisfies,
    Graph.toGraph, permutationEval]
  exact ⟨fun h i => h _ (List.get_mem _ _),
    fun h _ he => (List.get_of_mem he).elim fun i hi => hi ▸ h i⟩

/-- **Soundness**: an answer of `solve` satisfies every edge, for any instance. -/
theorem solve_sound [Inhabited α] {labels : List α} {g : Graph (α → α)} {σ : ℕ → α}
    (h : solve labels g = some σ) : ∀ i, (g.toGraph permutationEval).Satisfies σ i := by
  obtain ⟨hc, hσ⟩ := Option.ite_none_right_eq_some.1 h
  exact Option.some.inj hσ ▸ (check_eq_true_iff g _).1 hc

end Soundness

/-! ## Basic slot, potential, push, prune, and preimage lemmas -/

section Basic

variable {α : Type}

private theorem slots_mono {C : Type} (l : List (Edge C)) (n : ℕ) :
    n ≤ l.foldl (fun n e => max n (max e.src e.dst + 1)) n := by
  induction l generalizing n with
  | nil => exact le_rfl
  | cons e l ih => exact (le_max_left _ _).trans (ih _)

private theorem lt_slots_of_mem {C : Type} (l : List (Edge C)) (n : ℕ) {e : Edge C}
    (he : e ∈ l) :
    max e.src e.dst < l.foldl (fun n e => max n (max e.src e.dst + 1)) n := by
  induction l generalizing n with
  | nil => simp at he
  | cons d l ih =>
    rcases List.mem_cons.1 he with rfl | he
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        ((le_max_right _ _).trans (slots_mono l _))
    · exact ih _ he

/-- The first endpoint of an edge is below `slots g`. -/
theorem src_lt_slots {C : Type} {g : Graph C} {e : Edge C} (he : e ∈ g.edges) :
    e.src < slots g :=
  (le_max_left _ _).trans_lt (lt_slots_of_mem g.edges g.vertices he)

/-- The second endpoint of an edge is below `slots g`. -/
theorem dst_lt_slots {C : Type} {g : Graph C} {e : Edge C} (he : e ∈ g.edges) :
    e.dst < slots g :=
  (le_max_right _ _).trans_lt (lt_slots_of_mem g.edges g.vertices he)

/-- The slots include the declared vertices. -/
theorem vertices_le_slots {C : Type} (g : Graph C) : g.vertices ≤ slots g :=
  slots_mono _ _

/-- On a well-formed graph the slots are exactly the declared vertices. -/
theorem slots_eq_vertices {C : Type} {g : Graph C} (hg : g.WellFormed) :
    slots g = g.vertices := by
  have hg' : ∀ e ∈ g.edges, e.src < g.vertices ∧ e.dst < g.vertices := hg
  unfold slots
  generalize g.edges = l at hg'
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨he, hl⟩ := List.forall_mem_cons.1 hg'
    rw [List.foldl_cons, max_eq_left (by omega)]
    exact ih hl

/-- The incident edges of `v` are the edges with `v` as an endpoint. -/
theorem mem_adj {g : Graph (α → α)} {v : ℕ} {e : Edge (α → α)} :
    e ∈ adj g v ↔ e ∈ g.edges ∧ (e.src = v ∨ e.dst = v) := by
  simp [adj, incident]

namespace State

/-- The unvisited slots. -/
@[expose] def unvisited (S : State α) : Finset ℕ :=
  (Finset.range S.table.length).filter fun v => (S.get v).isNone

/-- The termination measure of the search: unvisited slots plus stack entries. -/
@[expose] def potential (S : State α) : ℕ := S.unvisited.card + S.stack.length

/-- A weighted potential: the weights of the unvisited slots and of the stack entries. -/
@[expose] def wpot (S : State α) (w : ℕ → ℕ) : ℕ := ∑ v ∈ S.unvisited, w v + (S.stack.map w).sum

/-- With unit weights the weighted potential is the potential. -/
theorem wpot_one (S : State α) : S.wpot (fun _ => 1) = S.potential := by
  simp [wpot, potential]

end State

/-- `push` stores its table. -/
theorem get_push_self {S : State α} {w : ℕ} (hw : w < S.table.length) (f : α → α) :
    (push S w f).get w = some f :=
  getD_set_self hw

/-- `push` leaves the other slots alone. -/
theorem get_push_ne (S : State α) {w v : ℕ} (h : w ≠ v) (f : α → α) :
    (push S w f).get v = S.get v :=
  getD_set_ne h

/-- `push` keeps the number of slots. -/
theorem length_push (S : State α) (w : ℕ) (f : α → α) :
    (push S w f).table.length = S.table.length :=
  List.length_set

/-- `push` removes its slot from `unvisited`. -/
theorem unvisited_push (S : State α) (w : ℕ) (f : α → α) :
    (push S w f).unvisited = S.unvisited.erase w := by
  ext v
  simp only [State.unvisited, Finset.mem_filter, Finset.mem_range, Finset.mem_erase,
    length_push]
  rcases eq_or_ne w v with rfl | hv
  · by_cases hw : w < S.table.length
    · simp [get_push_self hw]
    · simp [hw]
  · simp [get_push_ne S hv, Ne.symm hv]

/-- An unvisited slot in range is in `unvisited`. -/
theorem mem_unvisited {S : State α} {w : ℕ} (hw : w < S.table.length)
    (hnone : S.get w = none) : w ∈ S.unvisited := by
  simp [State.unvisited, hw, hnone]

/-- Pushing an unvisited slot in range preserves the potential. -/
theorem potential_push {S : State α} {w : ℕ} (hw : w < S.table.length)
    (hnone : S.get w = none) (f : α → α) : (push S w f).potential = S.potential := by
  have hmem := mem_unvisited hw hnone
  have hpos : 0 < S.unvisited.card := Finset.card_pos.mpr ⟨w, hmem⟩
  rw [State.potential, unvisited_push, Finset.card_erase_of_mem hmem]
  simp only [State.potential, push, List.length_cons]
  omega

/-- Pruning updates only the candidate predicate by conjoining a Boolean test. -/
theorem prune_eq [DecidableEq α] (S : State α) (e : Edge (α → α)) :
    ∃ p : α → Bool, prune S e = { S with cand := fun a => S.cand a && p a } := by
  unfold prune
  split
  · exact ⟨_, rfl⟩
  · exact ⟨fun _ => true, by simp⟩

/-- Pruning keeps the stored tables unchanged. -/
theorem get_prune [DecidableEq α] (S : State α) (e : Edge (α → α)) (v : ℕ) :
    (prune S e).get v = S.get v := by
  obtain ⟨_, hp⟩ := prune_eq S e
  rw [hp]; rfl

/-- Pruning preserves the potential. -/
theorem potential_prune [DecidableEq α] (S : State α) (e : Edge (α → α)) :
    (prune S e).potential = S.potential := by
  obtain ⟨_, hp⟩ := prune_eq S e
  rw [hp]; rfl

/-- `preimage` inverts an injective table on the listed labels. -/
theorem preimage_apply [DecidableEq α] {labels : List α} {π : α → α} (hπ : Function.Injective π)
    {a : α} (ha : a ∈ labels) : preimage labels π (π a) = a := by
  unfold preimage
  cases h : labels.find? (fun b => decide (π b = π a)) with
  | none => exact absurd (by simp) ((List.find?_eq_none.1 h) a ha)
  | some b => exact hπ (by simpa using List.find?_some h)

end Basic

end Cslib.Complexity.UniqueGames.Propagation
