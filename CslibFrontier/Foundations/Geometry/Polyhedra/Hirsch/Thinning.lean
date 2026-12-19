/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.PairWeight

/-!
# Independent thinning and minimal-cut extraction

Introduces event independence `Law.Independent` for finite probability laws and studies thinning a
gate-admissible random set `available` by an independent fresh `Pins` process (`Gates.Draw`).
Proves the extraction inequality `Gates.Draw.extract`, showing that whenever the thinned set still
covers `tests.long`, either a bounded-size `near`-minimal cut is extracted or an unlikely frontier
or plateau failure occurs, as required in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Law.Independent`: pairwise independence of two events under a
  finite probability law.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Draw`: random available key set coupled with an
  independent fresh `Pins` process for thinning.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Draw.thin`: intersection of `draw.available` with the
  fresh successes.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Pins.family`: union bound bounding the probability that some set in
  a finite family succeeds by its `Pins` mass.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Draw.pinned`: every thinned key belongs to the
  underlying `pins.success` set.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Draw.extract`: probability bound for `draw.thin`
  covering `tests.long` without containing any cut in `gate.cuts near (paths 0)`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Thinning` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

variable {Ω I : Type*} [Fintype Ω] {p : Law Ω} (pins : Pins p I)

open Classical in
/-- Events `a` and `b` are independent under the finite probability law `p`. -/
def Law.Independent (p : Law Ω) (a b : Ω → Prop) :=
  p.prob (fun x => a x ∧ b x) = p.prob a * p.prob b

namespace Pins

open Classical in
/-- Union bound: the probability that some set in `s` is contained in `pins.success` is at most
`pins.mass s`. -/
theorem family (s : Finset (Finset I)) : p.prob (fun x => ∃ t ∈ s, t ⊆ pins.success x) ≤
    pins.mass s := by
  apply (p.union_finset s (fun t x => t ⊆ pins.success x)).trans_eq
  exact Finset.sum_congr rfl (fun t _ => pins.prob t)

open Classical in
/-- Bounds the probability that a random `M`-bounded selection of `K`-element sets, independent
of `pins.success` and supported on `event`, contains a succeeding set. -/
private theorem dynamic [Finite I] (select : Ω → Finset (Finset I)) (event : Ω → Prop) (M K : ℕ)
    (count : ∀ x, (select x).card ≤ M) (size : ∀ x s, s ∈ select x → s.card = K)
    (active : ∀ x s, s ∈ select x → event x)
    (indep : ∀ s, p.Independent (fun x => s ∈ select x) (fun x => s ⊆ pins.success x)) :
    p.prob (fun x => ∃ s ∈ select x, s ⊆ pins.success x) ≤ M * p.prob event * pins.rate ^ K := by
  let := Fintype.ofFinite I
  let valid := fun (s : Finset I) x => s ∈ select x
  have bound : ∑ s, p.prob (valid s) ≤ M * p.prob event := by
    apply p.multiplicity _ _ _ _ (fun s _ x hx => active x s hx)
    intro x
    simpa [valid] using count x
  calc
    _ ≤ ∑ s, p.prob (fun x => valid s x ∧ s ⊆ pins.success x) := p.union _
    _ = ∑ s, p.prob (valid s) * pins.rate ^ K := by
      apply Finset.sum_congr rfl
      intro s _
      rw [show p.prob _ = p.prob (valid s) * p.prob _ from indep s, pins.prob]
      by_cases he : s.card = K
      · rw [he]
      · have hn : ∀ x, ¬valid s x := fun x hx => he (size x s hx)
        simp [Law.prob, hn]
    _ ≤ _ := by
      rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right bound (pow_nonneg pins.pos.le _)

end Pins

namespace Trial

variable {Z : Type*} {place : I → Z} {K e d : ℕ} {tests : Tests place e d}

open Classical in
/-- Availability of a test system is downward closed under taking subsets. -/
private theorem Tests.Available.sub {s t : Finset I} (ha : tests.Available s)
    (ht : t ⊆ s) : tests.Available t := by
  intro g hg
  obtain ⟨l, hl, hh⟩ := ha g (ht hg)
  exact ⟨l, hl, fun j hj hm => hh j hj (ht hm)⟩

namespace Gates

variable {pins} {gamma alpha : ℝ} [Finite I] (gate : Gates pins place K gamma alpha)

open Classical in
/-- A random gate-possible key set `available ⊆ pins.success` that is independent of a fresh
`Pins` process used for thinning. -/
structure Draw (fresh : Pins p I) where
  /-- Random set of keys available before thinning. -/
  available : Ω → Finset I
  /-- Every realization of `available` is realizable inside `gate.pass`. -/
  old : ∀ x, gate.Possible (available x)
  /-- Every available key is pinned in the base `pins` process. -/
  pin : ∀ x, available x ⊆ pins.success x
  /-- Events depending only on `available` are independent of fresh-pin success events. -/
  independent : ∀ (E : Finset I → Prop) s,
    p.Independent (fun x => E (available x)) (fun x => s ⊆ fresh.success x)

namespace Draw

variable {gate} {fresh : Pins p I} (draw : gate.Draw fresh)

open Classical in
/-- The thinned key set obtained by intersecting `draw.available x` with `fresh.success x`. -/
def thin (x : Ω) := draw.available x ∩ fresh.success x

open Classical in
omit [Finite I] in
/-- The thinned key set remains a subset of `pins.success x`. -/
theorem pinned (x : Ω) : draw.thin x ⊆ pins.success x := Finset.inter_subset_left.trans (draw.pin x)

open Classical in
/-- Chooses a frontier family depending only on `draw.available` and bounds the probability that
`draw.available` covers `tests.long` while some size-`K` frontier leaf succeeds in `fresh`. -/
private theorem large (hs : gate.Serves tests) :
    ∃ leaves : Finset I → Finset (Finset I),
      (∀ x, tests.Frontier (draw.available x) K ∅ (leaves (draw.available x))) ∧
      p.prob (fun x => tests.long.Covers (draw.available x) ∧
        ∃ s ∈ leaves (draw.available x), s.card = K ∧ s ⊆ fresh.success x) ≤
        Tests.capacity K e d * p.prob (fun x => tests.long.Covers (draw.available x)) *
          fresh.rate ^ K := by
  have hex : ∀ a, ∃ leaves, leaves.card ≤ Tests.capacity K e d ∧
      (gate.Possible a → tests.Frontier a K ∅ leaves) := by
    intro a
    by_cases hp : gate.Possible a
    · obtain ⟨x, hx⟩ := hp
      obtain ⟨leaves, hl, hf⟩ := ((hs.available x).sub hx).frontier K
      exact ⟨leaves, hl, fun _ => hf⟩
    · exact ⟨∅, by simp, fun hh => (hp hh).elim⟩
  choose leaves hc hf using hex
  refine ⟨leaves, fun x => hf _ (draw.old x), ?_⟩
  let sel := fun a => (leaves a).filter (fun s => tests.long.Covers a ∧ s.card = K)
  apply le_trans _
    (fresh.dynamic (sel ∘ draw.available) (fun x => tests.long.Covers (draw.available x)) _ K
    (fun x => (Finset.card_filter_le ..).trans (hc _)) (fun _ _ hh => (Finset.mem_filter.mp hh).2.2)
    (fun _ _ hh =>
      (Finset.mem_filter.mp hh).2.1) (fun s => draw.independent (fun a => s ∈ sel a) s))
  exact p.mono (fun _ ⟨hh, s, hs, hk, hp⟩ => ⟨s, Finset.mem_filter.mpr ⟨hs, hh, hk⟩, hp⟩)

open Classical in
omit [Finite I] in
/-- Bounds the probability that `draw.thin` covers `tests.long` without containing any cut from
`gate.cuts near (paths 0)`, via frontier capacity and plateau non-minimality losses. -/
theorem extract [Fintype I] (hs : gate.Serves tests) (near : Trial I) (paths : ℕ → Trial I)
    {loss U : ℝ}
    (lower : ∀ j ≤ K, (paths 0).Refines (paths (j + 1)))
    (upper : (paths (K + 1)).Refines tests.short)
    (hloss : ∀ j ≤ K,
      pins.mass ((gate.cuts (paths j) (paths (j + 1))).filter (fun s => ¬near.Minimal s)) ≤ loss)
    (crude : p.prob (fun x => tests.long.Covers (draw.available x)) ≤ U) :
    p.prob (fun x => tests.long.Covers (draw.thin x) ∧
      ¬∃ s ∈ gate.cuts near (paths 0),
        s ⊆ draw.thin x) ≤ Tests.capacity K e d * U * fresh.rate ^ K + (K + 1) * loss := by
  obtain ⟨leaves, hf, hl⟩ := draw.large hs
  let large := fun x => tests.long.Covers (draw.available x) ∧
    ∃ s ∈ leaves (draw.available x), s.card = K ∧ s ⊆ fresh.success x
  let bad := fun j => (gate.cuts (paths j) (paths (j + 1))).filter (fun s => ¬near.Minimal s)
  let small := fun x => ∃ j ∈ Finset.range (K + 1), ∃ s ∈ bad j, s ⊆ pins.success x
  have hb : p.prob small ≤ (K + 1) * loss := by
    apply (p.union_finset (Finset.range (K + 1)) (fun j x => ∃ s ∈ bad j, s ⊆ pins.success x)).trans
    calc
      _ ≤ ∑ _ ∈ Finset.range (K + 1), loss := Finset.sum_le_sum fun j hj =>
        (pins.family _).trans (hloss j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      _ = _ := by simp
  have hlarge : p.prob large ≤ Tests.capacity K e d * U * fresh.rate ^ K := hl.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left crude (by positivity))
      (pow_nonneg fresh.pos.le _))
  apply le_trans _ ((p.either large small).trans (add_le_add hlarge hb))
  apply p.mono
  rintro x ⟨hc, hn⟩
  have sub : draw.thin x ⊆ draw.available x := Finset.inter_subset_left
  obtain ⟨s, hm, hsub⟩ := (hf x).2 _ sub (Finset.empty_subset _) hc
  obtain ⟨⟨_, hk⟩, he | he⟩ := (hf x).1 s hm
  · exact .inl ⟨hc.mono sub, s, hm, he, hsub.trans Finset.inter_subset_right⟩
  · obtain ⟨j, hj, t, ht, hc', hmin⟩ := plateau paths hk (upper s he)
    have hthin := ht.trans hsub
    have hsize := (Finset.card_le_card ht).trans hk
    obtain ⟨y, hy⟩ := draw.old x
    have hp : gate.Possible t := ⟨y, (hthin.trans sub).trans hy⟩
    have hh : ¬near.Minimal t := fun h =>
      hn ⟨t, gate.mem_cuts.mpr ⟨hsize, lower _ hj _ hc', h, hp⟩, hthin⟩
    exact .inr ⟨j, Finset.mem_range.mpr (by omega), t, Finset.mem_filter.mpr
      ⟨gate.mem_cuts.mpr ⟨hsize, hc', hmin, hp⟩, hh⟩, hthin.trans (draw.pinned x)⟩

end Draw
end Gates
end Trial
end Cslib.Polyhedra.Hirsch.Layer
