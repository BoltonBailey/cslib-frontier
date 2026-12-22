/-
Copyright (c) 2026 Ved Bhatawadekar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ved Bhatawadekar
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Pi

/-!
# Finite relations on typed schemas

A schema is a finite set of attributes, each with its own value type. Tables contain finitely
many rows without requiring finite value domains. Natural join combines compatible rows;
semijoin retains left rows with a matching right row. `join_semijoin_left` proves that this
reduction preserves the natural join.

The operations use set semantics: duplicate rows carry no multiplicity.

## Main definitions

* `Row` and `Table`: typed rows and finite tables.
* `Compatible`: agreement on shared attributes.
* `project`, `join` and `semijoin`: finite relational operations.

## Main results

* `mem_join`: restriction-based semantics of natural join.
* `semijoin_eq_project_join`: semijoin is the projection of the natural join to the left schema.
* `join_semijoin_left`, `join_semijoin_right`: semijoin reduction preserves natural join.
-/

public section

namespace Cslib.Database

variable {Attr : Type*} {D : Attr → Type*}

/-- A row assigns a value of the appropriate type to each attribute in its schema. -/
abbrev Row (D : Attr → Type*) (S : Finset Attr) := (a : S) → D a

/-- A finite table with set semantics over a typed schema. -/
abbrev Table (D : Attr → Type*) (S : Finset Attr) := Finset (Row D S)

variable [DecidableEq Attr] {S T : Finset Attr}

/-- Two rows agree wherever their schemas overlap. -/
@[expose] def Compatible (r : Row D S) (q : Row D T) : Prop :=
  ∀ (a : Attr) (hs : a ∈ S) (ht : a ∈ T), r ⟨a, hs⟩ = q ⟨a, ht⟩

omit [DecidableEq Attr] in
/-- Agreement of rows is symmetric. -/
theorem Compatible.symm {r : Row D S} {q : Row D T} (h : Compatible r q) :
    Compatible q r := fun a ht hs => (h a hs ht).symm

/-- Combine two rows, choosing the left value on their common attributes. -/
@[expose] def combine (r : Row D S) (q : Row D T) : Row D (S ∪ T) :=
  fun a => if h : a.val ∈ S then r ⟨a.val, h⟩
    else q ⟨a.val, (Finset.mem_union.mp a.property).resolve_left h⟩

/-- Restricting a combined row to its left schema recovers its left input. -/
@[simp] theorem restrict_combine_left (r : Row D S) (q : Row D T) :
    Finset.restrict₂ Finset.subset_union_left (combine r q) = r := by
  funext a
  simp [combine, a.property]

/-- Compatible rows are also recovered on the right schema. -/
theorem restrict_combine_right {r : Row D S} {q : Row D T} (h : Compatible r q) :
    Finset.restrict₂ Finset.subset_union_right (combine r q) = q := by
  funext a
  by_cases hs : a.val ∈ S
  · simpa [combine, hs] using h a.val hs a.property
  · simp [combine, hs]

/-- Combining restrictions of a row recovers the row. -/
@[simp] theorem combine_restrict (t : Row D (S ∪ T)) :
    combine (Finset.restrict₂ Finset.subset_union_left t)
      (Finset.restrict₂ Finset.subset_union_right t) = t := by
  funext a
  by_cases hs : a.val ∈ S <;> simp [combine, hs]

omit [DecidableEq Attr] in
/-- Restrictions of a row to two schemas agree on their common attributes. -/
theorem compatible_restrict {V : Finset Attr} (hS : S ⊆ V) (hT : T ⊆ V) (t : Row D V) :
    Compatible (Finset.restrict₂ hS t) (Finset.restrict₂ hT t) :=
  fun _ _ _ => rfl

variable [∀ a, DecidableEq (D a)]

instance decidableCompatible (r : Row D S) (q : Row D T) : Decidable (Compatible r q) :=
  inferInstanceAs (Decidable (∀ (a : Attr) (hs : a ∈ S) (ht : a ∈ T),
    r ⟨a, hs⟩ = q ⟨a, ht⟩))

/-- Project a finite table onto a subset of its attributes, removing duplicate rows. -/
@[expose] def project (h : S ⊆ T) (R : Table D T) : Table D S :=
  R.image (Finset.restrict₂ h)

omit [DecidableEq Attr] in
/-- A projected row is the restriction of an input row. -/
@[simp] theorem mem_project {h : S ⊆ T} {R : Table D T} {r : Row D S} :
    r ∈ project h R ↔ ∃ t ∈ R, Finset.restrict₂ h t = r := Finset.mem_image

/-- Natural join enumerates compatible pairs and combines their rows. -/
@[expose] def join (R : Table D S) (Q : Table D T) : Table D (S ∪ T) :=
  ((R ×ˢ Q).filter fun p : Row D S × Row D T => Compatible p.1 p.2).image
    fun p => combine p.1 p.2

/-- Semijoin retains exactly the left rows with a compatible right row. -/
@[expose] def semijoin (R : Table D S) (Q : Table D T) : Table D S :=
  R.filter fun r => ∃ q ∈ Q, Compatible r q

/-- Membership in a semijoin is existence of a matching right row. -/
@[simp] theorem mem_semijoin {R : Table D S} {Q : Table D T} {r : Row D S} :
    r ∈ semijoin R Q ↔ r ∈ R ∧ ∃ q ∈ Q, Compatible r q := by
  classical
  simp [semijoin]

/-- Natural join agrees with independently stated restriction-based semantics. -/
@[simp] theorem mem_join {R : Table D S} {Q : Table D T} {t : Row D (S ∪ T)} :
    t ∈ join R Q ↔
      Finset.restrict₂ Finset.subset_union_left t ∈ R ∧
      Finset.restrict₂ Finset.subset_union_right t ∈ Q := by
  classical
  simp only [join, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨r, q⟩, ⟨⟨hr, hq⟩, hc⟩, rfl⟩
    simpa [restrict_combine_right hc] using And.intro hr hq
  · rintro ⟨hr, hq⟩
    exact ⟨(_, _), ⟨⟨hr, hq⟩, compatible_restrict Finset.subset_union_left
      Finset.subset_union_right t⟩, combine_restrict t⟩

/-- Semijoin only removes rows. -/
theorem semijoin_subset (R : Table D S) (Q : Table D T) : semijoin R Q ⊆ R := by
  intro r hr
  exact (mem_semijoin.mp hr).1

/-- No left row can match an empty right table. -/
@[simp] theorem semijoin_empty (R : Table D S) :
    semijoin R (∅ : Table D T) = ∅ := by
  ext r
  simp

/-- Filtering an empty left table leaves it empty. -/
@[simp] theorem empty_semijoin (Q : Table D T) :
    semijoin (∅ : Table D S) Q = ∅ := by
  ext r
  simp

/-- Reducing the left relation by semijoin preserves the natural join. -/
theorem join_semijoin_left (R : Table D S) (Q : Table D T) :
    join (semijoin R Q) Q = join R Q := by
  ext t
  simp only [mem_join, mem_semijoin]
  constructor
  · rintro ⟨⟨hr, _⟩, hq⟩
    exact ⟨hr, hq⟩
  · rintro ⟨hr, hq⟩
    exact ⟨⟨hr, _, hq,
      compatible_restrict Finset.subset_union_left Finset.subset_union_right t⟩, hq⟩

/-- Reducing the right relation by semijoin preserves the natural join. -/
theorem join_semijoin_right (R : Table D S) (Q : Table D T) :
    join R (semijoin Q R) = join R Q := by
  ext t
  simp only [mem_join, mem_semijoin]
  constructor
  · rintro ⟨hr, hq, _⟩
    exact ⟨hr, hq⟩
  · rintro ⟨hr, hq⟩
    exact ⟨hr, hq, _, hr,
      compatible_restrict Finset.subset_union_right Finset.subset_union_left t⟩

/-- Semijoin is the projection of the natural join to the left schema. -/
theorem semijoin_eq_project_join (R : Table D S) (Q : Table D T) :
    semijoin R Q = project Finset.subset_union_left (join R Q) := by
  ext r
  simp only [mem_semijoin, mem_project, mem_join]
  constructor
  · rintro ⟨hr, q, hq, hc⟩
    exact ⟨combine r q, ⟨by rwa [restrict_combine_left], by rwa [restrict_combine_right hc]⟩,
      restrict_combine_left r q⟩
  · rintro ⟨t, ⟨hr, hq⟩, rfl⟩
    exact ⟨hr, _, hq, compatible_restrict Finset.subset_union_left Finset.subset_union_right t⟩

end Cslib.Database
