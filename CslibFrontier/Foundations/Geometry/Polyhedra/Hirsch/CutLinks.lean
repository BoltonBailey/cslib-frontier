/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.CutMass

/-!
# Site-local resampling couplings and link-mass bounds

Defines a site-local resampling coupling `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Resample` that
resamples pins at a single site `site : Z` while fixing all off-site pins and preserving the
marginal law `p`. Using `Resample` and the transfer property of `Tests`, bounds the pin mass of
any family of listed cuts strictly containing a fixed pin set `s` in terms of `pins.weight s`
(`Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.ListAt.link`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Resample`: coupling of pre- and post-resampling
  outcomes `(before, after)` at a single site `site` preserving the marginal law `p`, fixing
  off-site pin successes, bounding newly hit on-site pins, and preserving realizable cut weights.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.ListAt.link`: given resampling couplings at every site,
  any family of listed cuts strictly containing `s` satisfies
  `gamma * pins.mass family ≤ capacity K e d * (alpha + (K * e + d + 1) * pins.rate) * weight s`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.CutLinks` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer.Trial.Gates

universe u

variable {Ω : Type u} {I Z : Type*} [Fintype Ω] {p : Law Ω} {place : I → Z} {K e d : ℕ}
  {tests : Tests place e d} {pins : Pins p I} {gamma alpha : ℝ}

open Classical in
/-- Coupling of pre- and post-resampling outcomes at a single site `site : Z`, fixing all off-site
pin successes and controlling on-site pin hits and passing-set probabilities. -/
structure Resample (gate : Gates pins place K gamma alpha) (site : Z) where
  /-- Finite sample space carrying the resampling coupling. -/
  Resp : Type u
  /-- Finite-type instance for the coupled sample space `Resp`. -/
  [finite : Fintype Resp]
  /-- Probability law on the coupled space `Resp`. -/
  law : Law Resp
  /-- Pre-resampling outcome projection. -/
  before : Resp → Ω
  /-- Post-resampling outcome projection. -/
  after : Resp → Ω
  /-- The post-resampling outcome `after` has marginal law `p`. -/
  marginal : ∀ E, law.prob (fun x => E (after x)) = p.prob E
  /-- Off-site pin successes are identical before and after resampling. -/
  fixed : ∀ x g, place g ≠ site → (g ∈ pins.success (before x) ↔ g ∈ pins.success (after x))
  /-- For any off-site pin set `s` and post-resampling choice `f (after x)` of at most `N` keys at
  `site`, hitting `s` and some key of `f (after x)` in `before` has probability at most
  `N * pins.rate * pins.weight s`. -/
  extra : ∀ (s : Finset I) (f : Ω → Finset I) (N : ℕ), site ∉ s.image place →
    (∀ x, (f x).card ≤ N ∧ ∀ i ∈ f x, place i = site) →
    law.prob (fun x => s ⊆ pins.success (before x) ∧ ∃ i ∈ f (after x),
      i ∈ pins.success (before x)) ≤
      N * pins.rate * pins.weight s
  /-- Every realizable set `s` of size `≤ K` passes in `before` while keeping its off-site keys
  passing in `after` with probability at least `gamma * pins.weight s`. -/
  possible : ∀ s : Finset I, s.card ≤ K → (∃ x, s ⊆ gate.pass x) →
    gamma * pins.weight s ≤ law.prob (fun x => s ⊆ gate.pass (before x) ∧
      ∀ i ∈ s, place i ≠ site → i ∈ gate.pass (after x))

attribute [instance] Resample.finite

variable {gate : Gates pins place K gamma alpha} {family : Finset (Finset I)}
  (hl : gate.ListAt tests family) (hs : gate.Serves tests) (s : Finset I)

open Classical in
include hl hs in
/-- Resampling at a fresh site `place g ∉ s.image place` bounds the pin mass of a listed family
containing `s` whose `g`-free members all cover `tests.next g`. -/
private theorem ListAt.foreign {g : I} (rs : gate.Resample (place g))
    (fresh : place g ∉ s.image place) (contains : ∀ t ∈ family, s ⊆ t)
    (some : ∃ t ∈ family, g ∈ t) (transfer : ∀ t ∈ family, g ∉ t → (tests.next g).Covers t) :
    gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) * (alpha + (d + 1) * pins.rate) *
      pins.weight s := by
  have hex x : ∃ f : Finset I, (f.card ≤ d + 1 ∧ ∀ i ∈ f, place i = place g) ∧
      (¬gate.bad g x → ∀ t ∈ family, (∀ i ∈ t, place i ≠ place g → i ∈ gate.pass x) →
        ∃ i ∈ f, i ∈ t) := by
    by_cases hb : gate.bad g x
    · exact ⟨∅, by simp, fun h => (h hb).elim⟩
    obtain ⟨path, hp, hh⟩ := hs x g hb
    refine ⟨insert g (keysAt place path {place g}),
      ⟨(Finset.card_insert_le ..).trans (Nat.add_le_add_right (tests.nextBound g _ hp _) 1),
        by simp⟩, fun _ t ht hpass => ?_⟩
    by_cases hg : g ∈ t
    · exact ⟨g, by simp, hg⟩
    obtain ⟨i, hi, hit⟩ := transfer t ht hg path hp
    have eq : place i = place g := Classical.byContradiction fun hn => hn (hh i hi (hpass i hit hn))
    exact ⟨i, by simp [hi, eq], hit⟩
  choose f hsize hf using hex
  let A x := gate.bad g (rs.after x) ∧ s ⊆ pins.success (rs.after x)
  let B x := s ⊆ pins.success (rs.before x) ∧
    ∃ i ∈ f (rs.after x), i ∈ pins.success (rs.before x)
  have ha : rs.law.prob A ≤ alpha * pins.weight s := by
    obtain ⟨t, ht, hgt⟩ := some
    obtain ⟨⟨hk, _, _⟩, x, hx⟩ := hl _ ht
    rw [rs.marginal (fun x => gate.bad g x ∧ s ⊆ pins.success x)]
    exact (div_le_iff₀ (pins.positive s)).mp <| gate.compatible x g (hx hgt) s
      ((contains _ ht).trans hx) ((Finset.card_le_card (contains _ ht)).trans hk)
  have hb : rs.law.prob B ≤ (d + 1) * pins.rate * pins.weight s := by
    simpa only [Nat.cast_add, Nat.cast_one] using rs.extra s f (d + 1) fresh hsize
  rw [mul_assoc]
  refine (hl.estimate hs rs.law rs.before
    (fun t x => t ⊆ gate.pass (rs.before x) ∧
      ∀ i ∈ t, place i ≠ place g → i ∈ gate.pass (rs.after x))
    (fun x => A x ∨ B x)
    (fun t ht => rs.possible t (hl _ ht).1.1 (hl _ ht).2) (fun _ _ _ hh => hh.1)
    fun t ht x hh => ?_).trans <|
    mul_le_mul_of_nonneg_left ((rs.law.either A B).trans (by linarith)) (by positivity)
  have pin := hh.1.trans (gate.pinned _)
  have fixed := (contains _ ht).trans pin
  by_cases bad : gate.bad g (rs.after x)
  · exact .inl ⟨bad, fun i hi =>
      (rs.fixed _ _ fun he => fresh (he ▸ Finset.mem_image_of_mem place hi)).mp (fixed hi)⟩
  · obtain ⟨i, hi, hmem⟩ := hf _ bad t ht hh.2
    exact .inr ⟨fixed, i, hi, pin hmem⟩

open Classical in
include hl hs in
/-- Link-mass bound: assuming site-local resampling couplings at every site and `0 ≤ alpha`, any
listed family of strict supersets of `s` satisfies
`gamma * pins.mass family ≤ capacity K e d * (alpha + (K * e + d + 1) * pins.rate) * weight s`. -/
theorem ListAt.link (change : ∀ z, Nonempty (gate.Resample z)) (ha : 0 ≤ alpha)
    (contains : ∀ t ∈ family, s ⊂ t) :
    gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) *
      (alpha + (K * e + d + 1) * pins.rate) * pins.weight s := by
  have hp := pins.pos
  have hw := pins.positive s
  rcases family.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simp only [Pins.mass, Finset.sum_empty, mul_zero]
    positivity
  obtain ⟨path, hpath, hmiss⟩ := missed ((hl _ ht).1.2.2 _ (contains _ ht))
  let a := keysAt place path (s.image place)
  have hsize : a.card ≤ K * e := (tests.shortBound.sites hpath _).trans
    (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
      ((Finset.card_lt_card (contains _ ht)).trans_le (hl _ ht).1.1).le))
  let P (t : Finset I) := ∃ i ∈ a, i ∈ t
  let right := family.filter (fun t => ¬P t)
  have hl₂ : gate.ListAt tests right := hl.sub (Finset.filter_subset ..)
  have h₁ : gamma * pins.mass (family.filter P) ≤ (Tests.capacity K e d : ℝ) *
      (K * e * pins.rate * pins.weight s) := by
    refine ((hl.sub (Finset.filter_subset ..)).bound hs
      (event := fun x => s ⊆ pins.success x ∧ ∃ i ∈ a, i ∈ pins.success x)
      fun t ht x hx => ?_).trans ?_
    · obtain ⟨ht, i, hi, hm⟩ := Finset.mem_filter.mp ht
      exact ⟨(contains _ ht).subset.trans (hx.trans (gate.pinned _)),
        i, hi, gate.pinned _ (hx hm)⟩
    · gcongr
      refine (pins.extra s a fun i hi hm => hmiss ⟨i, (mem_at.mp hi).1, hm⟩).trans ?_
      gcongr
      exact_mod_cast hsize
  have h₂ : gamma * pins.mass right ≤ (Tests.capacity K e d : ℝ) *
      (alpha + (d + 1) * pins.rate) * pins.weight s := by
    rcases right.eq_empty_or_nonempty with hre | ⟨u, hu⟩
    · simp only [hre, Pins.mass, Finset.sum_empty, mul_zero]
      positivity
    obtain ⟨pre, g, rest, he, h⟩ :=
      ((tests.refines _ (hl₂ _ hu).1.2.1 _ hpath).mono (Finset.subset_biUnion_of_mem id hu)).first
    obtain ⟨v, hv, hg⟩ := Finset.mem_biUnion.mp h.2
    exact hl₂.foreign hs s (Classical.choice (change _))
      (fun hm => (Finset.mem_filter.mp hv).2 ⟨g, mem_at.mpr ⟨by simp [he], hm⟩, hg⟩)
      (fun t ht => (contains _ (Finset.mem_filter.mp ht).1).subset) ⟨v, hv, hg⟩
      fun t ht hn => tests.transfer _ _ _ (he ▸ hpath) t (hl₂ _ ht).1.2.1
        (fun hf => h.1 (hf.mono (Finset.subset_biUnion_of_mem id ht))) hn
  rw [← pins.mass_split family P, mul_add]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Cslib.Polyhedra.Hirsch.Layer.Trial.Gates
