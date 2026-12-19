/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Screens
import CslibFrontier.Tactic.FinsetCard

/-!
# Path trials, minimal cuts, and local cut branching

Defines sets of key-sequences (`Cslib.Polyhedra.Hirsch.Layer.Trial`), hitting-set covers
(`Trial.Hit`, `Trial.Covers`), inclusion-minimal covers (`Trial.Minimal`), refinement and transfer
relations between short, long, and continuation trials (`Trial.Refines`, `Trial.Transfers`), and
per-site occurrence bounds (`Trial.keysAt`, `Trial.Bounded`). Packages these into the test system
`Cslib.Polyhedra.Hirsch.Layer.Trial.Tests` and proves the bounded branching lemma
`Cslib.Polyhedra.Hirsch.Layer.Trial.Tests.branch`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Trial`: set of key paths `Set (List I)`.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Hit`, `Cslib.Polyhedra.Hirsch.Layer.Trial.Covers`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Minimal`: path hitting, trial covering, and minimality of a
  cover.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Refines`, `Cslib.Polyhedra.Hirsch.Layer.Trial.Transfers`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.keysAt`, `Cslib.Polyhedra.Hirsch.Layer.Trial.Bounded`: cover
  refinement, continuation transfer, keys landing in a site set, and per-site multiplicity bounds.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Tests`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Tests.Available`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Tests.Branches`: short/long/continuation test system,
  availability of site-confined continuations on a set `a`, and bounded branching property.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Trial.Hit.mono`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Covers.mono`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Covers.nonempty`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.missed`: basic monotonicity and witness lemmas for covers.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Hit.first`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Minimal.essential`: first-hit decomposition of a path and
  essential-witness paths for minimal covers.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.mem_at`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Bounded.sites`: membership and cardinality bound for
  `keysAt`.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Tests.branch`: any available set `a` satisfies
  `tests.Branches a K (K * e + 1 + d)`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.CutPaths` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

open Classical in
/-- A family of key sequences `List I` tested against finite key sets. -/
abbrev Trial (I : Type*) := Set (List I)

namespace Trial

variable {I Z : Type*} (place : I → Z)

open Classical in
/-- Key set `s` hits `path` if some element of `path` lies in `s`. -/
def Hit (s : Finset I) (path : List I) := ∃ g ∈ path, g ∈ s

open Classical in
/-- Key set `s` covers `paths` if `s` hits every path in `paths`. -/
def Covers (paths : Trial I) (s : Finset I) := ∀ path ∈ paths, Hit s path

open Classical in
/-- Key set `s` is minimal for `paths` if no proper subset of `s` covers `paths`. -/
def Minimal (paths : Trial I) (s : Finset I) := ∀ t ⊂ s, ¬paths.Covers t

open Classical in
/-- Trial `p` refines `q` if every cover of `q` also covers `p`. -/
def Refines (p q : Trial I) := ∀ s, q.Covers s → p.Covers s

open Classical in
/-- Whenever `pre ++ g :: rest ∈ short` and a `long`-cover `s` misses `pre` and `g`, `s` must
cover the continuation trial `next g`. -/
def Transfers (short long : Trial I) (next : I → Trial I) :=
  ∀ pre g rest, pre ++ g :: rest ∈ short → ∀ s, long.Covers s → ¬Hit s pre → g ∉ s →
    (next g).Covers s

open Classical in
/-- Finite set of keys appearing in `path` whose site under `place` lies in `sites`. -/
def keysAt (path : List I) (sites : Finset Z) := path.toFinset.filter (fun g => place g ∈ sites)

open Classical in
/-- Every path in `paths` contains at most `e` distinct keys mapped to any single site `j`. -/
def Bounded (paths : Trial I) (e : ℕ) := ∀ path ∈ paths, ∀ j, (keysAt place path {j}).card ≤ e

variable {place} {s t : Finset I} {paths : Trial I} {path : List I}

open Classical in
/-- Hitting a path is upward-closed under subset inclusion. -/
theorem Hit.mono (hh : Hit s path) (hs : s ⊆ t) : Hit t path := by
  obtain ⟨g, hg, hm⟩ := hh
  exact ⟨g, hg, hs hm⟩

open Classical in
/-- Covering a trial is upward-closed under subset inclusion. -/
theorem Covers.mono (hc : paths.Covers s) (hs : s ⊆ t) : paths.Covers t := fun l hl =>
    (hc l hl).mono hs

open Classical in
/-- Any cover of a nonempty trial is nonempty. -/
theorem Covers.nonempty (hc : paths.Covers s) (hn : paths.Nonempty) : s.Nonempty := by
  obtain ⟨l, hl⟩ := hn
  obtain ⟨g, _, hg⟩ := hc l hl
  exact ⟨g, hg⟩

open Classical in
/-- If `s` fails to cover `paths`, some path in `paths` is missed by `s`. -/
theorem missed (hn : ¬paths.Covers s) : ∃ path ∈ paths, ¬Hit s path := by
  unfold Covers at hn
  push Not at hn
  exact hn

open Classical in
/-- Any hit path decomposes as `pre ++ g :: rest` at its first element `g ∈ s`, with `s` missing
`pre`. -/
theorem Hit.first (hh : Hit s path) : ∃ pre g rest, path = pre ++ g :: rest ∧ ¬Hit s pre ∧ g ∈ s :=
    by
  induction path with
  | nil => simp [Hit] at hh
  | cons g rest ih =>
    by_cases hg : g ∈ s
    · exact ⟨[], g, rest, rfl, by simp [Hit], hg⟩
    · have hr : Hit s rest := by simpa [Hit, hg] using hh
      obtain ⟨pre, j, tail, rfl, hn, hj⟩ := ih hr
      exact ⟨g :: pre, j, tail, rfl, by simpa [Hit, hg] using hn, hj⟩

open Classical in
/-- In a minimal cover `s` of `paths`, every element `g ∈ s` is the first hit of some path in
`paths`. -/
theorem Minimal.essential (hm : paths.Minimal s) (hc : paths.Covers s) {g : I} (hg : g ∈ s) :
    ∃ pre rest, pre ++ g :: rest ∈ paths ∧ ¬ Hit s pre := by
  obtain ⟨path, hp, hn⟩ := missed (hm _ (Finset.erase_ssubset hg))
  obtain ⟨pre, j, rest, rfl, hpre, hj⟩ := (hc path hp).first
  have : j = g := by
    by_contra h
    exact hn ⟨j, by simp, Finset.mem_erase.mpr ⟨h, hj⟩⟩
  subst j
  exact ⟨pre, rest, hp, hpre⟩

open Classical in
/-- Membership characterization for `keysAt place path sites`. -/
@[simp] theorem mem_at {sites : Finset Z} {g : I} :
    g ∈ keysAt place path sites ↔ g ∈ path ∧ place g ∈ sites := by simp [keysAt]

open Classical in
/-- If `paths` has at most `e` keys per site, then any `path ∈ paths` has at most `sites.card * e`
keys mapped into `sites`. -/
theorem Bounded.sites {e : ℕ} (hb : paths.Bounded place e) (hp : path ∈ paths) (sites : Finset Z) :
    (keysAt place path sites).card ≤ sites.card * e := by
  induction sites using Finset.induction_on with
  | empty => simp [keysAt]
  | @insert j sites hj ih =>
    have he : keysAt place path (insert j sites) =
      keysAt place path sites ∪ keysAt place path {j} := by
      ext
      simp
      tauto
    rw [he, Finset.card_insert_of_notMem hj, add_mul, one_mul]
    exact (Finset.card_union_le ..).trans (Nat.add_le_add ih (hb _ hp _))

open Classical in
/-- Test system pairing `short`, `long`, and continuation trials `next` with refinement, transfer,
and per-site key multiplicity bounds `e` and `d`. -/
structure Tests (place : I → Z) (e d : ℕ) where
  /-- Shorter trial refined by `long`. -/
  short : Trial I
  /-- Longer target trial covered by cuts. -/
  long : Trial I
  /-- Continuation trial triggered when a `long`-cover misses a prefix and key `g` of a `short`
  path. -/
  next : I → Trial I
  /-- Every cover of `long` also covers `short`. -/
  refines : short.Refines long
  /-- Transfer property from `short` and `long` into `next`. -/
  transfer : short.Transfers long next
  /-- Per-site key multiplicity bound `e` on `short`. -/
  shortBound : short.Bounded place e
  /-- Per-site key multiplicity bound `d` on every continuation trial `next g`. -/
  nextBound : ∀ g, (next g).Bounded place d

namespace Tests

variable {e d : ℕ} (tests : Tests place e d)

open Classical in
/-- Set `a` is available for `tests` if every `g ∈ a` admits a continuation path in `tests.next g`
whose intersections with `a` all lie at site `place g`. -/
def Available (a : Finset I) :=
  ∀ g ∈ a, ∃ path ∈ tests.next g, ∀ j ∈ path, j ∈ a → place j = place g

open Classical in
/-- Bounded branching property on `a`: every non-`short`-covering subset `s ⊆ a` of size `< K`
admits a set `choices` of size `≤ M` that intersects every `long`-covering superset `t ⊆ a` of `s`
outside `s`. -/
def Branches (a : Finset I) (K M : ℕ) :=
  ∀ s ⊆ a, s.card < K → ¬tests.short.Covers s →
    ∃ choices : Finset I, choices.card ≤ M ∧ ∀ t ⊆ a, s ⊆ t → tests.long.Covers t →
      ∃ g ∈ choices, g ∈ t ∧ g ∉ s

open Classical in
/-- Any available set `a` satisfies bounded branching with branching factor `K * e + 1 + d`. -/
theorem branch {a : Finset I} (ha : tests.Available a) (K : ℕ) :
    tests.Branches a K (K * e + 1 + d) := by
  intro s hsa hK hmiss
  obtain ⟨path, hp, hn⟩ := missed hmiss
  let sites := s.image place
  let first := keysAt place path sites
  have hs : sites.card ≤ K := Finset.card_image_le.trans hK.le
  have hsize : first.card ≤ K * e :=
    (tests.shortBound.sites hp sites).trans (Nat.mul_le_mul_right _ hs)
  have avoid : ∀ g ∈ path, g ∉ s := fun g hg hm => hn ⟨g, hg, hm⟩
  by_cases hh : Hit (a \ first) path
  swap
  · refine ⟨first, by omega, fun t ht _ hc => ?_⟩
    obtain ⟨g, hg, hg'⟩ := tests.refines _ hc _ hp
    exact ⟨g, by_contra (fun h => hh ⟨g, hg, Finset.mem_sdiff.mpr ⟨ht hg', h⟩⟩), hg', avoid g hg⟩
  obtain ⟨pre, g, rest, he, hpre, hg⟩ := hh.first
  have hp' : g ∈ path := by simp [he]
  obtain ⟨hga, hnf⟩ := Finset.mem_sdiff.mp hg
  have free : place g ∉ sites := fun h => hnf (mem_at.mpr ⟨hp', h⟩)
  obtain ⟨tail, ht, hallow⟩ := ha g hga
  let extra := keysAt place tail {place g}
  have hex : extra.card ≤ d := tests.nextBound g tail ht _
  refine ⟨insert g (first ∪ extra), ?_, fun t hta _ hc => ?_⟩
  · finset_card
  by_cases hgf : ∃ j ∈ first, j ∈ t
  · obtain ⟨j, hj, hm⟩ := hgf
    exact ⟨j, by simp [hj], hm, avoid j (mem_at.mp hj).1⟩
  by_cases hgt : g ∈ t
  · exact ⟨g, by simp, hgt, avoid g hp'⟩
  have sub : t ⊆ a \ first := fun j hj => Finset.mem_sdiff.mpr ⟨hta hj, fun h => hgf ⟨j, h, hj⟩⟩
  obtain ⟨j, hj, hm⟩ := tests.transfer _ _ _ (he ▸ hp) t hc (fun h => hpre (h.mono sub)) hgt tail ht
  have hsite := hallow j hj (hta hm)
  have hj' : j ∈ extra := mem_at.mpr ⟨hj, Finset.mem_singleton.mpr hsite⟩
  refine ⟨j, by simp [hj'], hm, fun h => ?_⟩
  exact free (hsite ▸ Finset.mem_image_of_mem _ h)

end Tests
end Trial
end Cslib.Polyhedra.Hirsch.Layer
