/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.LocalBits

/-!
# Three-layer sites, rounds, budgets, and board trips

Specializes `World I (n * 3)` to a `Board I n` grouped into `n` three-layer sites (`place`), each
having two opposite shores (`Shore`) flanking a middle layer (`Middle`), with directed coordinates
`loc` and `num`. Defines rounds (`Board.Round`) carrying middle-layer marks and rank-decreasing
same-layer jumps, layer-indexed step budgets (`Budget`), and budgeted trips (`Round.Trip`) whose
charged key sequences form the trial families `Round.test` and `Round.paths` in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board`: `World` with `n * 3` layers forming `n` three-layer sites.
* `Cslib.Polyhedra.Hirsch.Layer.Board.place`, `Cslib.Polyhedra.Hirsch.Layer.Board.Middle`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Shore`, `Cslib.Polyhedra.Hirsch.Layer.Board.loc`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.num`: site index, middle/shore predicates, and directed layer
  and site coordinates.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round`: directed middle-layer marks and same-layer
  rank-decreasing jumps on a board.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Budget`, `Cslib.Polyhedra.Hirsch.Layer.Board.flat`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.atLayer`, `Cslib.Polyhedra.Hirsch.Layer.Board.ahead`:
  per-layer step budgets and standard constant, indicator, and forward-ray budgets.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.charge`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Move`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Ends`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.test`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.paths`: charged steps, allowed moves, budgeted trips,
  termination predicate, and induced trial families.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.num_lt`, `Cslib.Polyhedra.Hirsch.Layer.Board.same`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.reverse`, `Cslib.Polyhedra.Hirsch.Layer.Board.loc_step`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.shore_loc`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.middle_step`: arithmetic identities for directed board
  coordinates and stepping from middle vertices to shores.
* `Cslib.Polyhedra.Hirsch.Layer.Board.ahead_one`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.ahead_step`: unit bound and one-step decomposition of the
  `ahead` budget.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.charge_mem`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.basic`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.falls`: charge membership, basic step moves, and strict
  rank decrease along moves.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.more`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.append`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.widen`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.member`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.test_mono`: budget/area monotonicity, concatenation,
  charged-key site/rank bounds, and trial refinement for trips.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Board` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

open Classical in
/-- A `World` of `n * 3` layers organized into `n` consecutive three-layer sites. -/
abbrev Board (I : Type*) (n : ℕ) := World I (n * 3)

namespace Board

variable {I : Type*} {n : ℕ} (w : Board I n)

open Classical in
/-- Site index `w.layer i / 3 ∈ {0, …, n - 1}` of vertex `i`. -/
def place (i : I) := w.layer i / 3
open Classical in
/-- Vertex `i` lies on the middle layer (`layer ≡ 1 mod 3`) of its three-layer site. -/
def Middle (i : I) := w.layer i % 3 = 1
open Classical in
/-- Vertex `i` lies on the `d`-shore of its site (`layer ≡ 2 mod 3` for east, `0 mod 3` for
west). -/
def Shore (d : Bool) (i : I) := w.layer i % 3 = if d then 2 else 0

open Classical in
/-- Directed layer coordinate of `i`, increasing eastward (`d = true`) or westward (`d = false`). -/
def loc (d : Bool) (i : I) := if d then w.layer i else n * 3 - 1-w.layer i

open Classical in
/-- Directed site index `w.loc d i / 3` of vertex `i` in direction `d`. -/
def num (d : Bool) (i : I) := w.loc d i / 3

open Classical in
/-- Every directed site index `w.num d i` is strictly less than `n`. -/
theorem num_lt (d : Bool) (i : I) : w.num d i < n := by
  have := w.bound i
  unfold num loc
  split <;> omega

open Classical in
/-- Two vertices have the same directed site index `w.num d` iff they share the same `place`. -/
theorem same (d : Bool) (i j : I) : w.num d i = w.num d j ↔ w.place i = w.place j := by
  have := w.bound i
  have := w.bound j
  cases d <;> simp [num, loc, place]
  omega

open Classical in
/-- Reversing direction reflects site indices via `w.num (!d) i + w.num d i + 1 = n`. -/
theorem reverse (d : Bool) (i : I) : w.num (!d) i + w.num d i + 1 = n := by
  have := w.bound i
  cases d <;> simp [num, loc] <;> omega

open Classical in
/-- Taking one `d`-step from a live vertex `i` increments `w.loc d` by `1`. -/
theorem loc_step (d : Bool) {i : I} (hi : w.live i) : w.loc d (w.step i d) = w.loc d i + 1 := by
  have := w.bound i
  have := w.east i hi
  have := w.west i hi
  cases d <;> simp [loc] <;> omega

open Classical in
/-- Vertex `i` lies on the `d`-shore iff its directed coordinate satisfies `w.loc d i % 3 = 2`. -/
theorem shore_loc (d : Bool) (i : I) : w.Shore d i ↔ w.loc d i % 3 = 2 := by
  have := w.bound i
  cases d <;> simp [Shore, loc]
  omega

open Classical in
/-- Vertex `i` lies on the middle layer iff `w.loc d i % 3 = 1` in either direction `d`. -/
private theorem middle_loc (d : Bool) (i : I) : w.Middle i ↔ w.loc d i % 3 = 1 := by
  have := w.bound i
  cases d <;> simp [Middle, loc]
  omega

open Classical in
/-- Stepping in direction `d` from a live middle vertex reaches the `d`-shore of the same site. -/
theorem middle_step {i : I} (hm : w.Middle i) (hl : w.live i) (d : Bool) :
    w.Shore d (w.step i d) ∧ w.place (w.step i d) = w.place i := by
  have := w.loc_step d hl
  have := (w.middle_loc d i).mp hm
  rw [w.shore_loc, ← w.same d]
  unfold num
  omega

open Classical in
/-- A round structure on `w` specifying marked live middle transitions and same-layer
rank-decreasing jumps. -/
structure Round where
  /-- Predicate marking a live middle vertex `i` when stepping in direction `d`. -/
  mark : I → Bool → Prop
  /-- Every marked vertex is live and lies on the middle layer of its site. -/
  middle : ∀ i d, mark i d → w.Middle i ∧ w.live i
  /-- Additional directed jump relation allowed at each vertex. -/
  jump : I → Bool → I → Prop
  /-- Every jump starts at a live vertex, preserves layer, and strictly decreases `w.rank`. -/
  localJump : ∀ i d j, jump i d j → w.live i ∧ w.layer j = w.layer i ∧ w.rank j < w.rank i

open Classical in
/-- A per-layer step budget assigning an upper bound on visits to each layer index. -/
abbrev Budget := ℕ → ℕ

open Classical in
/-- Constant budget allowing `d` steps at every layer. -/
def flat (d : ℕ) : Budget := fun _ => d

open Classical in
/-- Unit budget allocating `1` step at layer `j` and `0` elsewhere. -/
def atLayer (j : ℕ) : Budget := fun k => if k = j then 1 else 0

open Classical in
/-- Indicator budget allocating `1` step to every layer weakly ahead of `w.layer i` in direction
`d`. -/
def ahead (d : Bool) (i : I) : Budget :=
  fun j => if (if d then w.layer i ≤ j else j ≤ w.layer i) then 1 else 0

open Classical in
/-- The forward-ray budget `w.ahead d i` is pointwise bounded by `flat 1`. -/
theorem ahead_one (d : Bool) (i : I) : w.ahead d i ≤ flat 1 := by
    intro j; simp only [ahead, flat]; split_ifs <;> omega

open Classical in
/-- Stepping in direction `d` from a live vertex `i` splits `w.ahead d i` into `atLayer (w.layer i)`
plus `w.ahead d (w.step i d)`. -/
theorem ahead_step (d : Bool) {i : I} (hi : w.live i) :
    atLayer (w.layer i) + w.ahead d (w.step i d) = w.ahead d i := by
  have := w.east i hi
  have := w.west i hi
  ext j
  cases d <;> simp only [atLayer, ahead, Pi.add_apply, Bool.false_eq_true,
    ↓reduceIte] <;> split_ifs <;> omega

namespace Round

variable {w} (r : w.Round)

open Classical in
/-- Singleton list `[w.step i d]` if `r.mark i d` holds, and empty otherwise. -/
def charge (i : I) (d : Bool) : List I := if r.mark i d then [w.step i d] else []

open Classical in
/-- Membership characterization of `r.charge i d`. -/
theorem charge_mem {i j : I} {d : Bool} : j ∈ r.charge i d ↔ r.mark i d ∧ j = w.step i d := by
  by_cases h : r.mark i d <;> simp [charge, h]

open Classical in
/-- Allowed one-step transition from a live vertex `i` in direction `d`: either the basic step
`w.step i d` or a round jump `r.jump i d j`. -/
def Move (i : I) (d : Bool) (j : I) := w.live i ∧ (j = w.step i d ∨ r.jump i d j)

open Classical in
/-- Taking the basic step `w.step i d` from a live vertex `i` is always a valid `Move`. -/
theorem basic {i : I} (hi : w.live i) (d : Bool) : r.Move i d (w.step i d) := ⟨hi,.inl rfl⟩

open Classical in
/-- Every allowed move strictly decreases `w.rank`. -/
theorem falls {i j : I} {d : Bool} (hm : r.Move i d j) : w.rank j < w.rank i := by
  rcases hm with ⟨hl, rfl | hh⟩
  · exact w.decrease _ hl _
  · exact (r.localJump _ _ _ hh).2.2

open Classical in
/-- Inductive relation `r.Trip area i j b path`: a sequence of allowed moves inside `area` from
`i` to `j` whose layer visit counts fit within budget `b` and whose charged steps form `path`. -/
inductive Trip (area : Set ℕ) : I → I → Budget → List I → Prop
  | nil {i b} : Trip area i i b []
  | go {i j k d b a path} (inside : w.place i ∈ area) (move : r.Move i d j)
      (allow : atLayer (w.layer i) + a ≤ b) (tail : Trip area j k a path) :
      Trip area i k b (r.charge i d ++ path)

open Classical in
/-- Stopping condition for a `d`-test in `area`: either a dead vertex inside `area`, or a
`(!d)`-shore vertex outside `area`. -/
def Ends (w : Board I n) (area : Set ℕ) (d : Bool) (i : I) :=
  (w.place i ∈ area ∧ ¬w.live i) ∨ (w.place i ∉ area ∧ w.Shore (!d) i)

open Classical in
/-- Trial of charged key lists produced by trips from `i` within budget `b` that terminate at a
vertex satisfying `Ends w area d`. -/
def test (area : Set ℕ) (d : Bool) (b : Budget) (i : I) : Trial I :=
  {path | ∃ j, Ends w area d j ∧ r.Trip area i j b path}

open Classical in
/-- Trial of all charged key lists produced by trips from `i` inside `area` within budget `b`. -/
def paths (area : Set ℕ) (b : Budget) (i : I) : Trial I :=
  {path | ∃ j, r.Trip area i j b path}

variable {r} {area : Set ℕ} {i j k : I} {a b c : Budget} {path path' : List I}

open Classical in
/-- Trips are monotone under increasing the per-layer step budget. -/
theorem Trip.more (h : r.Trip area i j a path) (hb : a ≤ b) : r.Trip area i j b path := by
  cases h with
  | nil => exact .nil
  | go hi hm ha ht => exact .go hi hm (ha.trans hb) ht

open Classical in
/-- Concatenating two compatible trips adds their budgets and appends their charged key lists. -/
theorem Trip.append (h : r.Trip area i j a path) (h' : r.Trip area j k b path') :
    r.Trip area i k (a + b) (path ++ path') := by
  induction h with
  | nil => exact h'.more (fun _ => Nat.le_add_left ..)
  | go hi hm ha ht ih =>
    rw [List.append_assoc]
    exact .go hi hm (by rw [← add_assoc]; exact add_le_add_left ha _) (ih h')

open Classical in
/-- Trips are monotone under enlarging the allowed site set `area`. -/
theorem Trip.widen (h : r.Trip area i j a path) {s : Set ℕ}
    (hs : area ⊆ s) : r.Trip s i j a path := by
  induction h with
  | nil => exact .nil
  | go hi hm ha ht ih => exact .go (hs hi) hm ha ih

open Classical in
/-- Every charged key `g` on a trip from `i` in `area` lies in `area` and has strictly smaller
`w.rank` than `i`. -/
theorem Trip.member (h : r.Trip area i j a path) {g : I} (hg : g ∈ path) :
    w.place g ∈ area ∧ w.rank g < w.rank i := by
  induction h with
  | nil => simp at hg
  | go hi hm ha ht ih =>
    rcases List.mem_append.mp hg with hh | hh
    · obtain ⟨hc, rfl⟩ := r.charge_mem.mp hh
      exact ⟨(w.middle_step (r.middle _ _ hc).1 hm.1 _).2.symm ▸ hi, w.decrease _ hm.1 _⟩
    · exact ⟨(ih hh).1, (ih hh).2.trans (r.falls hm)⟩

open Classical in
/-- Increasing the budget makes `r.test` harder to cover, so smaller-budget tests refine larger
ones. -/
theorem test_mono (r : w.Round) (area : Set ℕ) (d : Bool) (i : I) (h : a ≤ b) :
    (r.test area d a i).Refines (r.test area d b i) := by
  rintro s hs path ⟨j, hj, hp⟩
  exact hs path ⟨j, hj, hp.more h⟩

end Round
end Board
end Cslib.Polyhedra.Hirsch.Layer
