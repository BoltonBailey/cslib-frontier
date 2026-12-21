/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.CutLoss

/-!
# Ordering and trichotomy of minimal trial cuts

Defines a precedence relation `Before` along path families (`Trial`) and packages rank-decreasing
transferring trial systems into `Core`. On any `Core`, disjoint mutually minimal cuts (`Good`) are
ordered by the asymmetric dominance relation `Newer`, yielding the dichotomy `Good.order` used to
locate heavy cuts in the Hirsch layer construction of [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Trial.Before`: precedence of hitting set `s` strictly before `t`
  along every path of a trial.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Falls`: strict rank decrease along continuation trials.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Core`: coupled short/long/path/near/far trial system with
  transfer and rank-decreasing properties.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Core.Cut`, `Cslib.Polyhedra.Hirsch.Layer.Trial.Core.Good`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Core.Newer`: long-covering short-minimal cuts, mutually
  near-minimal disjoint cut pairs, and the strict precedence ordering between them.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Trial.Before.missed`: a prefix missing `s` also misses `t` when
  `s` precedes `t`.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Falls.older`: every key in a minimal cover of a
  rank-decreasing continuation trial has strictly smaller rank than the origin key.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Core.Good.order`: every good pair of cuts satisfies
  `Newer s t` or `Newer t s`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.CutOrder` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer.Trial

variable {I : Type*} {s t : Finset I}

/-- Every path in `paths` hits `s` strictly before encountering any element of `t`. -/
def Before (paths : Trial I) (s t : Finset I) :=
  ∀ pre g rest, pre ++ g :: rest ∈ paths → g ∈ t → Hit s pre

/-- If `s` precedes `t` along `paths`, any prefix of a path in `paths` avoiding `s` also
avoids `t`. -/
theorem Before.missed {paths : Trial I} (hb : paths.Before s t) {pre tail : List I}
    (hh : pre ++ tail ∈ paths) (hn : ¬Hit s pre) : ¬Hit t pre := fun hit => by
  obtain ⟨a, g, b, rfl, h⟩ := hit.first
  obtain ⟨j, hj, hm⟩ := hb a g (b ++ tail) (by simpa using hh) h.2
  exact hn ⟨j, List.mem_append_left _ hj, hm⟩

/-- Every element appearing on a path in `next g` has strictly smaller `rank` than `g`. -/
def Falls (rank : I → ℕ) (next : I → Trial I) :=
  ∀ g path, path ∈ next g → ∀ j ∈ path, rank j < rank g

/-- Under a rank-decreasing continuation trial `next`, every key in a minimal cover of `next g`
has strictly smaller `rank` than `g`. -/
theorem Falls.older {rank : I → ℕ} {next : I → Trial I} (hf : Falls rank next) {g : I}
    (hc : (next g).Covers s) (hm : (next g).Minimal s) : ∀ j ∈ s, rank j < rank g :=
  fun j hj => (hm.essential hc hj).elim fun _ ⟨_, hp, _⟩ => hf _ _ hp j (by simp)

/-- A rank-decreasing system of short, long, ambient, near, and far trials supporting cut
transfer and precedence ordering. -/
structure Core (rank : I → ℕ) where
  /-- Short trial used to enforce minimality of cuts. -/
  short : Trial I
  /-- Long trial that cuts must cover. -/
  long : Trial I
  /-- Ambient path family along which cut precedence is measured. -/
  paths : Trial I
  /-- Near continuation trial at each key, used for mutual minimality and rank decrease. -/
  near : I → Trial I
  /-- Far continuation trial at each key, receiving transferred covers. -/
  far : I → Trial I
  /-- The short trial contains at least one path. -/
  inhabited : short.Nonempty
  /-- Every short trial path belongs to the ambient family `paths`. -/
  includes : short ⊆ paths
  /-- Every cover of `long` is also a cover of `short`. -/
  refines : short.Refines long
  /-- Avoiding a `long`-cover up to a key `g` transfers the cover to `far g`. -/
  transfer : paths.Transfers long far
  /-- For every key `g`, every cover of `far g` also covers `near g`. -/
  nested : ∀ g, (near g).Refines (far g)
  /-- Every key appearing on a `near g` path has strictly smaller rank than `g`. -/
  falls : Falls rank near

namespace Core

variable {rank : I → ℕ} (core : Core rank)

/-- A cut in `core`: a set `s` covering `core.long` that is minimal for `core.short`. -/
def Cut (s : Finset I) := core.long.Covers s ∧ core.short.Minimal s

/-- Two sets `s` and `t` are `Good` in `core` if they are disjoint and each is `near g`-minimal
for every key `g` in the other. -/
def Good (s t : Finset I) :=
  Disjoint s t ∧ (∀ g ∈ s, (core.near g).Minimal t) ∧ (∀ g ∈ t, (core.near g).Minimal s)

/-- `s` is strictly newer than `t` in `core`: they form a `Good` pair, `s` precedes `t` along
`core.paths`, and every `g ∈ s` transfers to a `far g`-cover `t` of strictly smaller ranks. -/
def Newer (s t : Finset I) := core.Good s t ∧ core.paths.Before s t ∧
  ∀ g ∈ s, (core.far g).Covers t ∧ ∀ j ∈ t, rank j < rank g

variable {core}

/-- Symmetry of the `Good` relation on cut pairs. -/
private theorem Good.symm (hg : core.Good s t) : core.Good t s := ⟨hg.1.symm, hg.2.2, hg.2.1⟩

/-- If a path in `core.paths` avoids a cut `t` before reaching a key `g ∈ s` of a `Good` pair
`(s, t)`, then `t` covers `core.far g` and every key in `t` has strictly smaller rank than `g`. -/
private theorem Good.at_key (hg : core.Good s t) (ht : core.Cut t) {pre rest : List I} {g : I}
    (hp : pre ++ g :: rest ∈ core.paths) (hm : g ∈ s) (hn : ¬Hit t pre) :
    (core.far g).Covers t ∧ ∀ j ∈ t, rank j < rank g :=
  have hc := core.transfer _ _ _ hp _ ht.1 hn (Finset.disjoint_left.mp hg.1 hm)
  ⟨hc, core.falls.older (core.nested g _ hc) (hg.2.1 g hm)⟩

/-- If `(s, t)` is a `Good` pair of cuts and `t` does not precede `s`, then `s` is `Newer`
than `t`. -/
private theorem Good.newer (hg : core.Good s t) (hs : core.Cut s) (ht : core.Cut t)
    (hn : ¬core.paths.Before t s) : core.Newer s t := by
  simp only [Before, not_forall] at hn
  obtain ⟨pre, g, rest, hp, h⟩ := hn
  have first : core.paths.Before s t := fun a j b hh hj => Classical.byContradiction fun hmiss =>
    ((hg.at_key ht hp h.1 h.2).2 j hj).not_gt ((hg.symm.at_key hs hh hj hmiss).2 g h.1)
  refine ⟨hg, first, fun j hj => ?_⟩
  obtain ⟨a, b, hh, hmiss⟩ := hs.2.essential (core.refines _ hs.1) hj
  exact hg.at_key ht (core.includes hh) hj (first.missed (core.includes hh) hmiss)

/-- Every `Good` pair of cuts in `core` is strictly ordered by `Newer` in one of the two
directions. -/
theorem Good.order (hg : core.Good s t) (hs : core.Cut s) (ht : core.Cut t) :
    core.Newer s t ∨ core.Newer t s := by
  by_cases hf : ¬core.paths.Before t s
  · exact .inl (hg.newer hs ht hf)
  refine .inr (hg.symm.newer ht hs fun hb => ?_)
  obtain ⟨path, hp⟩ := core.inhabited
  obtain ⟨pre, g, rest, rfl, h⟩ := (core.refines _ hs.1 _ hp).first
  exact hb.missed (core.includes hp) h.1 (not_not.mp hf _ _ _ (core.includes hp) h.2)

end Core
end Cslib.Polyhedra.Hirsch.Layer.Trial
