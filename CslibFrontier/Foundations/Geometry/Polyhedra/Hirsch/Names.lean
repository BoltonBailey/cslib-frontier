/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Realization

/-!
# Finite local naming, leg structures, and decoration models

Sets up the finite naming parameters (`Naming.P`, `Naming.R`, `Naming.M`, `Naming.H`, `Naming.N`),
hierarchical radius blocks (`Naming.length`, `Naming.block`), and finite node names
`Naming.NodeName u` built from depth-`r` local views of a vertex's layer, liveness, and symbol
tallies. Introduces leg-augmented boards (`Board.Legs`) and their `Legs.Decoration`s, and proves
that a safe decoration without a break on a bounded set `B` admits a finite `Network u (NodeName u)`
model (`Decoration.model`).

## Main definitions

* `Naming.P`, `Naming.R`, `Naming.M`, `Naming.H`, `Naming.N`, `Naming.length`, `Naming.block`:
  phase count, neighborhood radius, ball-size bound, branching factor, radius count, and
  hierarchical block partitioning of radii.
* `Naming.Radii`, `Naming.Label`, `Naming.Symbol`, `Naming.NodeData`, `Naming.NodeName`: finite
  types for radii, transition labels, local disambiguating symbols, vertex data, and depth-`r`
  node names.
* `Board.Legs`, `Legs.Node`, `Legs.empty`, `Legs.Decoration`: board equipped with a leg relation
  and per-vertex slot/symbol assignments.
* `Decoration.active`, `Decoration.fan`, `Decoration.symbol`, `Decoration.data`, `Decoration.name`:
  radius-`r` active network, combined transition graph, local vertex data, and finite node naming.
* `Decoration.Safe`, `Decoration.Fixed`, `Decoration.Break`: symbol-separation, block-constancy of
  slots, and view-splitting predicates on a decoration.

## Main results

* `Naming.Hpos`, `Naming.Npos`, `Naming.length_pos`, `Naming.ancestor`: positivity of naming
  parameters and inheritance of block equality from a parent block at phase `p` to earlier phases
  `q < p`.
* `Decoration.fall`, `Decoration.decrease`, `Decoration.names`, `Decoration.unique_break`: rank
  descent along `fan`, characterization of name equality, and uniqueness of the breaking radius
  between two vertices.
* `Decoration.model`: any safe decoration with no radius-`r` break inside a set `B` of size at
  most `M u` admits a finite network model on `NodeName u` agreeing with `A.active r` on balls in
  `B`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Names` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

namespace Naming

variable (u : Dials)

open Classical in
/-- Total number of ticket phases `2 * u.h` across all `u.h` stages. -/
def P := 2 * u.h
open Classical in
/-- Agreement radius `Network.window u + 2 + Network.size u * (u.D u.h).step` needed to localize
final trips and passes. -/
def R := Network.window u + 2 + Network.size u * (u.D u.h).step
open Classical in
/-- Upper bound `2 * Edges.bound (Network.Action u) (R u)` on the size of a two-sided radius-`R`
region. -/
def M := 2 * Edges.bound (Network.Action u) (R u)
open Classical in
/-- Per-phase block branching factor `2 * (P u + 1) * (M u) ^ 2 + 1` ensuring that most radii are
good. -/
def H := 2 * (P u + 1) * (M u) ^ 2 + 1
open Classical in
/-- Total number of naming radii `H u ^ (P u + 1)`. -/
def N := H u ^ (P u + 1)

open Classical in
/-- The branching factor `H u` is strictly positive. -/
theorem Hpos : 0 < H u := Nat.zero_lt_succ _
open Classical in
/-- The total number of naming radii `N u` is strictly positive. -/
theorem Npos : 0 < N u := pow_pos (Hpos u) _

open Classical in
/-- Finite index type `Fin (N u)` of naming radii. -/
abbrev Radii := Fin (N u)
open Classical in
/-- Transition label alphabet `Bool ⊕ (u.Ticket × Radii u)` combining board steps and
radius-indexed ticket slots. -/
abbrev Label := Bool ⊕ (u.Ticket × Radii u)
open Classical in
/-- Finite alphabet of local vertex symbols large enough to avoid collisions within radius
`M u + 1`. -/
abbrev Symbol := Fin (Edges.bound (Label u) (M u + 1) + 1)
open Classical in
/-- Per-vertex local summary recording board layer, liveness, and symbol tallies up to radius
`M u`. -/
abbrev NodeData := Fin (Network.size u) × Bool × (Fin (M u + 1) → Finset (Symbol u))
open Classical in
/-- Finite vertex name consisting of a radius `r : Radii u` together with the depth-`r` view of
`NodeData u`. -/
def NodeName := Σ r : Radii u, Edges.View (Label u) (NodeData u) r.val

open Classical in
instance : Fintype (NodeName u) :=
  inferInstanceAs (Fintype (Σ r : Radii u, Edges.View (Label u) (NodeData u) r.val))

open Classical in
/-- Width `H u ^ (P u - p)` of each phase-`p` radius block. -/
def length (p : ℕ) := H u ^ (P u - p)
open Classical in
/-- Index `r / length u p` of the phase-`p` block containing radius `r`. -/
def block (p r : ℕ) := r / length u p

open Classical in
/-- Every phase-`p` block length `length u p` is strictly positive. -/
theorem length_pos (p : ℕ) : 0 < length u p := pow_pos (Hpos u) _

open Classical in
/-- If `r` and `s` share the same parent block at phase `p ≤ P u`, then they lie in the same
block at every earlier phase `q < p`. -/
theorem ancestor {p q r s : ℕ} (hq : q < p) (hp : p ≤ P u)
    (h : block u p r / H u = block u p s / H u) : block u q r = block u q s := by
  have he : length u q = (length u p * H u) * H u ^ (p - q-1) := by
    unfold length
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  simp only [block, he, ← Nat.div_div_eq_div_mul]
  exact congrArg (· / _) h

end Naming

open Naming

open Classical in
/-- A `Board` on `X` equipped with a directional leg relation `along` connecting live middle
vertices to same-layer, same-step, non-increasing-rank vertices. -/
structure Legs (u : Dials) (X : Type*) where
  /-- Underlying board of height `u.a ^ u.h`. -/
  w : Board X (u.a ^ u.h)
  /-- Directional leg relation `along i d j` from `i` to `j` in direction `d`. -/
  along : X → Bool → X → Prop
  /-- Every leg `along i d j` starts at a live middle vertex `i`, lands at a live vertex `j` with
  the same layer and `d`-step, and has `j = i` or strictly lower rank. -/
  info : ∀ i d j, along i d j → w.Middle i ∧ w.live i ∧ w.live j ∧
    w.layer j = w.layer i ∧ w.step j d = w.step i d ∧ (j = i ∨ w.rank j < w.rank i)

namespace Legs

variable {u : Dials} {X : Type*} (L : Legs u X)

open Classical in
/-- Decoration data attached to a single vertex `i`: radius-indexed ticket slots following `along`
and a local disambiguating symbol. -/
structure Node (i : X) where
  /-- Ticket slot target for each ticket `a` and naming radius `r`. -/
  slot : u.Ticket → Radii u → X
  /-- Every slot either stays at `i` or follows a leg of `L` in direction `!(u.side a)`. -/
  valid : ∀ a r, slot a r = i ∨ L.along i (!(u.side a)) (slot a r)
  /-- Local symbol assigned to `i` to distinguish it from lower-rank neighbors. -/
  symbol : Symbol u

open Classical in
/-- Trivial node decoration at `i` with self-looping slots and symbol `0`. -/
def empty (i : X) : L.Node i := ⟨fun _ _ => i, fun _ _ => .inl rfl, 0⟩

open Classical in
/-- Global assignment of a `L.Node i` to every vertex `i : X`. -/
abbrev Decoration := ∀ i, L.Node i

namespace Decoration

variable {L} (A : L.Decoration)

open Classical in
/-- Network induced by decoration `A` at fixed naming radius `r`. -/
def active (r : Radii u) : Network u X where
  w := L.w
  slot a i := (A i).slot a r
  same a i := ((A i).valid a r).elim (congrArg L.w.layer) (fun h => (L.info _ _ _ h).2.2.2.1)
  jump a i hn := by
    have hh := L.info _ _ _ (((A i).valid a r).resolve_left hn)
    exact ⟨hh.2.1, hh.2.2.2.2.2.resolve_left hn⟩

open Classical in
/-- Combined transition graph on `X` following board steps on live vertices and all
`(ticket, radius)` slots of `A`. -/
def fan : Edges X (Label u) := fun i a => match a with
  | .inl d => if L.w.live i then L.w.step i d else i
  | .inr (t, r) => (A i).slot t r

open Classical in
/-- Every non-trivial transition along `A.fan` strictly decreases board rank. -/
theorem fall (i : X) (a : Label u) (hn : A.fan i a ≠ i) : L.w.rank (A.fan i a) < L.w.rank i := by
  rcases a with d | ⟨t, r⟩
  · by_cases hl : L.w.live i
    · simpa [fan, hl] using L.w.decrease i hl d
    · simp [fan, hl] at hn
  · exact ((A.active r).jump t i hn).2

open Classical in
/-- Every transition along `A.fan` is non-increasing in board rank. -/
theorem decrease (i : X) (a : Label u) : L.w.rank (A.fan i a) ≤ L.w.rank i := by
  by_cases he : A.fan i a = i
  · rw [he]
  · exact (A.fall i a he).le

open Classical in
/-- Symbol assigned to vertex `i` by decoration `A`. -/
def symbol (i : X) := (A i).symbol

open Classical in
/-- Local `NodeData u` at `i`: board layer, liveness flag, and symbol tallies up to radius
`M u`. -/
def data (i : X) : NodeData u := (⟨L.w.layer i, L.w.bound i⟩, decide (L.w.live i),
  fun k => A.fan.tally A.symbol k i)

open Classical in
/-- Finite radius-`r` node name of `i`, pairing `r` with its depth-`r` view of `A.data` under
`A.fan`. -/
def name (r : Radii u) (i : X) : NodeName u := ⟨r, A.fan.view A.data r i⟩

open Classical in
/-- Two vertices receive the same radius-`r` name iff their depth-`r` views of `A.data` agree. -/
theorem names (r : Radii u) (i j : X) :
    A.name r i = A.name r j ↔ A.fan.view A.data r.val i = A.fan.view A.data r.val j := by
      simp [name, NodeName]

open Classical in
/-- Decoration `A` is safe if no vertex shares its symbol with a strictly lower-rank vertex
within radius `M u + 1` in `A.fan`. -/
def Safe := ∀ i j, j ∈ A.fan.ball (M u + 1) i → L.w.rank j < L.w.rank i → A.symbol i ≠ A.symbol j

open Classical in
/-- Decoration `A` is fixed if each ticket slot `(A i).slot a r` depends on `r` only through its
phase-`(u.phase a)` block `block u (u.phase a) r`. -/
def Fixed := ∀ i a (r s : Radii u), block u (u.phase a) r.val = block u (u.phase a) s.val →
    (A i).slot a r = (A i).slot a s

open Classical in
/-- Vertices `i` and `j` break at radius `r` if their `A.data` views agree at depth `r` but
differ at depth `r + 1`. -/
def Break (r : ℕ) (i j : X) := A.fan.view A.data r i = A.fan.view A.data r j ∧
  A.fan.view A.data (r + 1) i ≠ A.fan.view A.data (r + 1) j

open Classical in
/-- Any pair of vertices `i`, `j` can break at most once across all radii. -/
theorem unique_break {i j : X} {r s : ℕ} (hr : A.Break r i j) (hs : A.Break s i j) : r = s := by
  rcases lt_trichotomy r s with hh | hh | hh
  · exact (hr.2 (A.fan.trunc A.data hh hs.1)).elim
  · exact hh
  · exact (hs.2 (A.fan.trunc A.data hh hr.1)).elim

open Classical in
/-- For a safe decoration `A` and a finite set `B` of size at most `M u` with no radius-`r`
break, there exists a finite model `Q : Network u (NodeName u)` agreeing with `A.active r` via
`A.name r` on every ball contained in `B`. -/
theorem model (safe : A.Safe) (r : Radii u) (p : ℕ) (B : Finset X) (hb : B.card ≤ M u)
    (good : ∀ i ∈ B, ∀ j ∈ B, ¬A.Break r i j) (x : X) :
    ∃ Q : Network u (NodeName u), ∀ k i, (A.active r).ball p k i ⊆ B →
      (A.active r).Agree Q (A.name r) p k i := by
  let _ : DecidableEq (Symbol u) := fun _ _ => propDecidable _
  let S := B.image A.symbol
  have bound : S.card ≤ M u := Finset.card_image_le.trans hb
  have data : ∀ i j, A.name r i = A.name r j → A.data i = A.data j :=
    fun i j h => A.fan.trunc A.data (Nat.zero_le _) ((A.names _ _ _).mp h)
  apply Network.Consistent.realize (rank := A.fan.score A.symbol S (M u)) _ x
  refine ⟨fun i j h => congrArg (fun a : NodeData u => a.1.val) (data i j h), ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact decide_eq_decide.mp (congrArg (fun a : NodeData u => a.2.1) (data i j h))
  · intro i j h
    apply Finset.sum_congr rfl
    intro k hk
    have hh := congrArg (fun a : NodeData u => a.2.2 ⟨k, Finset.mem_range.mp hk⟩) (data i j h)
    exact congrArg (fun s => (s ∩ S).card) hh
  · intro i hi j hj h a
    have eq : A.fan.view A.data (r.val + 1) i = A.fan.view A.data (r.val + 1) j :=
      by_contra fun hn => good i hi j hj ⟨(A.names _ _ _).mp h, hn⟩
    have each : ∀ a, A.name r (A.fan i a) = A.name r (A.fan j a) :=
      fun a => (A.names _ _ _).mpr (A.fan.targets _ eq a)
    rcases a with d | a
    · exact each (.inl d)
    · by_cases ha : u.phase a < p
      · simpa [Network.edges, ha, active, fan] using each (.inr (a, r))
      · simpa [Network.edges, ha] using h
  intro i hi a hn
  have ex : ∃ b, (A.active r).edges p i a = A.fan i b := by
    rcases a with d | a
    · exact ⟨.inl d, rfl⟩
    · by_cases ha : u.phase a < p
      · exact ⟨.inr (a, r), by simp [Network.edges, ha, active, fan]⟩
      · simp [Network.edges, ha] at hn
  obtain ⟨b, he⟩ := ex
  rw [he] at hn ⊢
  apply A.fan.score_falls A.symbol S bound (Finset.mem_image_of_mem _ hi)
  intro hh
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hh
  exact safe i j (A.fan.sub _ _ _ hj)
    ((A.fan.decreasing _ A.decrease _ _ j hj).trans_lt (A.fall _ _ hn)) he.symm

end Decoration
end Legs
end Cslib.Polyhedra.Hirsch.Layer.Board
