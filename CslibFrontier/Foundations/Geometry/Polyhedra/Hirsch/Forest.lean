/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Samples

/-!
# Labeled finite-height forests and forest program banks

Introduces `Cslib.Polyhedra.Hirsch.Forest`, a finite-height parent-pointer forest whose nodes record
ancestor paths labeled by choices in `Choice`, together with the associated viability game
(`Forest.Live`, `Forest.Wins`, `Forest.Viable`) used to instantiate program banks in
[OpenAI2026Hirsch]. Wraps finite forests as `Program`s (`Forest.program`), defines indexed disjoint
unions (`Forest.join`), proves that viability and ancestors commute with joins, and builds the
join-closed program bank `Forest.bank Choice height`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Forest`: finite-height forest assigning each coordinate a proper ancestor
  path of length at most `height`.
* `Cslib.Polyhedra.Hirsch.Forest.Live`, `Cslib.Polyhedra.Hirsch.Forest.Wins`,
  `Cslib.Polyhedra.Hirsch.Forest.Viable`: path-liveness, winning choice strategies, and viability
  of a usable coordinate set.
* `Cslib.Polyhedra.Hirsch.Forest.past`, `Cslib.Polyhedra.Hirsch.Forest.ancestors`: strict-ancestor
  set of a path and reflexive ancestor set of a node.
* `Cslib.Polyhedra.Hirsch.Forest.program`, `Cslib.Polyhedra.Hirsch.Forest.Presents`: `Program`
  induced by a finite forest and the presentation predicate for an existing `Program`.
* `Cslib.Polyhedra.Hirsch.Forest.tag`, `Cslib.Polyhedra.Hirsch.Forest.join`,
  `Cslib.Polyhedra.Hirsch.Forest.bank`: tagged disjoint union of a family of forests and the
  join-closed `Bank` of forest-presented programs.

## Main results

* `Cslib.Polyhedra.Hirsch.Forest.ancestors_bound`: every node has at most `height + 1` ancestors.
* `Cslib.Polyhedra.Hirsch.Forest.join_viable`, `Cslib.Polyhedra.Hirsch.Forest.join_ancestors`:
  viability and ancestor sets of `Forest.join` decompose componentwise over the index type.
* `Cslib.Polyhedra.Hirsch.Forest.accepts`: `Forest.bank Choice height` accepts `tree.program`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Forest` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

/-- A `Choice`-labeled parent-pointer forest on `Coord` of height at most `height`, where each
coordinate stores the list of `(parent, choice)` steps back to a root. -/
structure Forest (Coord Choice : Type*) (height : ℕ) where
  /-- Ancestor path from `idx` back to its root, ordered from immediate parent to root. -/
  path : Coord → List (Coord × Choice)
  /-- Consistency of parent paths: if `path idx = (parent, opt) :: tail`, then `path parent = tail`.
  -/
  proper : ∀ idx parent opt tail, path idx = (parent, opt) :: tail → path parent = tail
  /-- Every ancestor path has length at most `height`. -/
  bounded : ∀ idx, (path idx).length ≤ height

namespace Forest

variable {Coord Choice : Type*} {height : ℕ} (tree : Forest Coord Choice height)

/-- A path is live for `(usable, pick)` if every ancestor on the path lies outside `usable` and its
recorded choice matches `pick`. -/
def Live (usable : Set Coord) (pick : Coord → Choice) (path : List (Coord × Choice)) : Prop :=
  ∀ entry ∈ path, entry.1 ∉ usable ∧ pick entry.1 = entry.2

@[simp] theorem live_nil (usable : Set Coord) (pick : Coord → Choice) : Live usable pick [] := by
  simp [Live]

@[simp] theorem live_cons (usable : Set Coord) (pick : Coord → Choice) (idx opt tail) :
    Live usable pick ((idx, opt) :: tail) ↔ idx ∉ usable ∧ pick idx = opt ∧
      Live usable pick tail := by
  simp [Live, and_assoc]

/-- Strategy `pick` wins on `usable` if every full-height node with a live ancestor path belongs to
`usable`. -/
def Wins (usable : Set Coord) (pick : Coord → Choice) : Prop :=
  ∀ idx, Live usable pick (tree.path idx) → (tree.path idx).length = height → idx ∈ usable

/-- A coordinate set `usable` is viable in `tree` if it admits a winning choice strategy `pick`. -/
def Viable (usable : Set Coord) : Prop := ∃ pick, tree.Wins usable pick

/-- Set of coordinates appearing along `path`. -/
def past (path : List (Coord × Choice)) : Set Coord := {idx | ∃ opt, (idx, opt) ∈ path}

@[simp] theorem past_nil : past ([] : List (Coord × Choice)) = ∅ := by ext; simp [past]

@[simp] theorem past_cons (idx : Coord) (opt : Choice) (tail) :
    past ((idx, opt) :: tail) = insert idx (past tail) := by
  ext
  simp [past, exists_or]

/-- The coordinate set `past path` has cardinality at most `path.length`. -/
private theorem past_bound (path : List (Coord × Choice)) : (past path).ncard ≤ path.length := by
  induction path with
  | nil => simp
  | cons entry tail ih =>
    obtain ⟨idx, opt⟩ := entry
    rw [past_cons, List.length_cons]
    exact (ncard_insert_le ..).trans (Nat.add_le_add_right ih 1)

/-- Reflexive ancestor set of `idx` in `tree`: `idx` together with `past (tree.path idx)`. -/
def ancestors (idx : Coord) : Set Coord := insert idx (past (tree.path idx))

/-- Every node in a height-`height` forest has at most `height + 1` ancestors. -/
theorem ancestors_bound (idx : Coord) : (tree.ancestors idx).ncard ≤ height + 1 :=
  (ncard_insert_le ..).trans (Nat.add_le_add_right ((past_bound _).trans (tree.bounded idx)) 1)

-- mono-type: Program bundles Coord in Type
/-- `Program` induced by a finite forest `tree`, with viability `tree.Viable` and ancestor map
`tree.ancestors`. -/
abbrev program {Coord : Type} {Choice : Type*} {height : ℕ} (tree : Forest Coord Choice height)
    [Fintype Coord] [Nonempty Choice] : Program where
  Coord := Coord
  viable := tree.Viable
  allViable := ⟨fun _ => Classical.arbitrary _, fun _ _ _ => mem_univ _⟩
  ancestors := tree.ancestors
  self_mem idx := mem_insert idx _

/-- `tree` presents `prog` when `prog.viable` and `prog.ancestors` coincide with `tree.Viable` and
`tree.ancestors`. -/
def Presents {prog : Program} (tree : Forest prog.Coord Choice height) : Prop :=
  prog.viable = tree.Viable ∧ prog.ancestors = tree.ancestors

variable {Index : Type*} {coords : Index → Type*} (seq : ∀ idx, Forest (coords idx) Choice height)

/-- Embeds a path entry from component `idx` into the disjoint union `Sigma coords × Choice`. -/
def tag (idx : Index) (entry : coords idx × Choice) : Sigma coords × Choice :=
  (⟨idx, entry.1⟩, entry.2)

/-- Disjoint union of an indexed family of height-`height` forests on `Sigma coords`. -/
def join : Forest (Sigma coords) Choice height where
  path idx := ((seq idx.1).path idx.2).map (tag idx.1)
  proper := by
    rintro ⟨idx, coord⟩ parent opt tail he
    cases hh : (seq idx).path coord with
    | nil => simp [hh] at he
    | cons entry rest =>
      obtain ⟨src, label⟩ := entry
      simp only [hh, List.map_cons, List.cons.injEq, tag, Prod.mk.injEq] at he
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
      exact congrArg (List.map (tag idx)) ((seq idx).proper _ _ _ _ hh)
  bounded idx := by simpa using (seq idx.1).bounded idx.2

/-- Liveness of a path in `join seq` reduces to liveness of its pullback in component `idx`. -/
private theorem join_live (usable : Set (Sigma coords)) (pick : Sigma coords → Choice) (idx : Index)
    (coord) :
    Live usable pick ((join seq).path ⟨idx, coord⟩) ↔
      Live (Sigma.mk idx ⁻¹' usable) (pick ∘ Sigma.mk idx) ((seq idx).path coord) := by
  constructor
  · exact fun hh entry he => hh _ (List.mem_map.mpr ⟨entry, he, rfl⟩)
  · intro hh entry he
    obtain ⟨src, hs, rfl⟩ := List.mem_map.mp he
    exact hh src hs

/-- A set is viable in `join seq` iff its preimage in every component `seq idx` is viable. -/
theorem join_viable (usable : Set (Sigma coords)) :
    (join seq).Viable usable ↔ ∀ idx, (seq idx).Viable (Sigma.mk idx ⁻¹' usable) := by
  constructor
  · rintro ⟨pick, hp⟩ idx
    exact ⟨pick ∘ Sigma.mk idx, fun coord hh hl =>
      hp ⟨idx, coord⟩ ((join_live ..).mpr hh) (by simpa [join] using hl)⟩
  · intro hh
    choose pick hp using hh
    refine ⟨fun idx => pick idx.1 idx.2, ?_⟩
    rintro ⟨idx, coord⟩ hl he
    exact hp idx coord ((join_live ..).mp hl) (by simpa [join] using he)

/-- Ancestors of `⟨idx, coord⟩` in `join seq` are the `Sigma.mk idx` image of `coord`'s ancestors
in `seq idx`. -/
theorem join_ancestors (idx : Index) (coord : coords idx) :
    (join seq).ancestors ⟨idx, coord⟩ = Sigma.mk idx '' (seq idx).ancestors coord := by
  rw [ancestors, ancestors, image_insert_eq]
  congr 1
  ext other
  simp only [past, mem_ofPred_eq, join, List.mem_map, mem_image]
  constructor
  · rintro ⟨opt, ⟨src, label⟩, hm, he⟩
    exact ⟨src, ⟨label, hm⟩, (Prod.mk.inj he).1⟩
  · rintro ⟨src, ⟨label, hm⟩, rfl⟩
    exact ⟨label, (src, label), hm, rfl⟩

/-- Join-closed `Bank` consisting of all `Program`s presented by a `Forest` with alphabet `Choice`
and height `height`. -/
def bank (Choice : Type*) (height : ℕ) : Bank where
  accepts prog := ∃ tree : Forest prog.Coord Choice height, tree.Presents
  join := by
    intro Index inst seq hh
    choose tree ht using hh
    refine ⟨join tree, ?_, ?_⟩
    · funext usable
      apply propext
      rw [join_viable]
      exact forall_congr' fun idx => congrFun (ht idx).1 _ |>.to_iff
    · funext coord
      obtain ⟨idx, coord⟩ := coord
      rw [join_ancestors, ← (ht idx).2]

-- mono-type: Program bundles Coord in Type
/-- Every finite forest's induced program `tree.program` is accepted by `Forest.bank Choice height`.
-/
theorem accepts {Coord : Type} {Choice : Type*} {height : ℕ} (tree : Forest Coord Choice height)
    [Fintype Coord] [Nonempty Choice] :
    (bank Choice height).accepts tree.program := ⟨tree, rfl, rfl⟩

end Forest
end Cslib.Polyhedra.Hirsch
