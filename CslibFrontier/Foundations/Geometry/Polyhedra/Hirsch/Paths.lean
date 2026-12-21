/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Traversals

/-!
# Piecewise-linear broken paths and polygonal link chains

Converts between discrete polygonal chains (`Cslib.Polyhedra.Hirsch.Segments`), inductively typed
link chains (`Cslib.Polyhedra.Hirsch.Links`), and continuous paths with finite breakpoint sets
(`Cslib.Polyhedra.Hirsch.Broken`):

* `Cslib.Polyhedra.Hirsch.Broken`, `Broken.restrict`, `Broken.segment_subset`: continuous paths in
  `region` whose break-free subintervals contain the line segment between their endpoints.
* `Cslib.Polyhedra.Hirsch.Segments.broken`: every non-trivial polygonal chain of `len` segments
  lifts to a `Broken` path with strictly fewer than `len` breakpoints.
* `Cslib.Polyhedra.Hirsch.Links`, `Links.append`, `Links.segments`, `links_of_breaks`: assembling
  polygonal chains of length at most `factor * (breaks cuts a b + 1)` from break-free subinterval
  link bounds.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Broken`: continuous path in `region` with chord closure on break-free
  subintervals.
* `Cslib.Polyhedra.Hirsch.Links`: inductive polygonal chain of segments inside `region`.

## Main results

* `Cslib.Polyhedra.Hirsch.Broken.restrict`, `Cslib.Polyhedra.Hirsch.Broken.segment_subset`:
  restriction and break-free segment containment for `Broken` paths.
* `Cslib.Polyhedra.Hirsch.Segments.broken`: continuous parameterization of a polygonal chain with
  at most `len - 1` cuts.
* `Cslib.Polyhedra.Hirsch.Links.append`, `Cslib.Polyhedra.Hirsch.Links.segments`,
  `Cslib.Polyhedra.Hirsch.links_of_breaks`: concatenation, conversion to `Segments`, and
  break-counted link assembly.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Paths` of [OpenAI2026Hirsch] (source revision `3344da5`),
generalized to any real topological vector space (`[ContinuousAdd Space] [ContinuousSMul ℝ Space]`)
without requiring a norm. Internal single-segment helpers (`line`, `line_start`, `line_stop`,
`broken_line`, `prepend`) are `private`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {Space : Type*} [AddCommGroup Space] [Module ℝ Space]
  {region : Set Space} {a b : ℝ} {cuts : Finset ℝ} {path : ℝ → Space}

private def line (first last : Space) (stop t : ℝ) : Space := (stop - t) • (first - last) + last

private theorem line_start (first last : Space) (stop : ℝ) :
    line first last stop (stop - 1) = first := by
  simp [line]

private theorem line_stop (first last : Space) (stop : ℝ) :
    line first last stop stop = last := by
  simp [line]

section Broken

variable [TopologicalSpace Space]

/-- A continuous path mapping `[a, b]` into `region` such that every break-free subinterval
`[s, t]` contains the closed segment `[path s, path t]` inside `path '' [s, t]`. -/
structure Broken (region : Set Space) (path : ℝ → Space) (cuts : Finset ℝ) (a b : ℝ) : Prop where
  /-- Continuity of the path. -/
  continuous : Continuous path
  /-- The image of `[a, b]` lies inside `region`. -/
  inside : MapsTo path (Icc a b) region
  /-- Break-free subintervals contain the line segment between their endpoints. -/
  chord : ∀ s t, a ≤ s → s ≤ t → t ≤ b → breaks cuts s t = 0 →
    segment ℝ (path s) (path t) ⊆ path '' Icc s t

/-- Restricting a `Broken` path to a subinterval `[s, t] ⊆ [a, b]` preserves `Broken`. -/
theorem Broken.restrict (hp : Broken region path cuts a b) {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) :
    Broken region path cuts s t :=
  ⟨hp.continuous, fun _ hh => hp.inside ⟨hs.trans hh.1, hh.2.trans ht⟩,
    fun u v hu huv hv => hp.chord u v (hs.trans hu) huv (hv.trans ht)⟩

/-- If `[a, b]` contains no interior breakpoints of a `Broken` path, the closed segment
`[path a, path b]` lies in `region`. -/
theorem Broken.segment_subset (hp : Broken region path cuts a b) (hab : a ≤ b)
    (hz : breaks cuts a b = 0) : segment ℝ (path a) (path b) ⊆ region :=
  (hp.chord a b le_rfl hab le_rfl hz).trans hp.inside.image_subset

private theorem broken_line [ContinuousAdd Space] [ContinuousSMul ℝ Space]
    {first last : Space} (hs : segment ℝ first last ⊆ region) (stop : ℝ) :
    Broken region (line first last stop) ∅ (stop - 1) stop :=
  ⟨((continuous_const.sub continuous_id).smul continuous_const).add continuous_const,
   fun t ⟨hl, hu⟩ => hs ⟨stop - t, 1 - (stop - t), by linarith, by linarith, by ring,
     show _ = (stop - t) • (first - last) + last by module⟩,
   fun s t _ hst _ _ _ ⟨u, v, hu, hv, he, hx⟩ =>
     ⟨u * s + v * t, convex_Icc s t (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hu hv he, by
       simp only [← hx, line, show u = 1 - v by linarith]
       module⟩⟩

private theorem prepend [ContinuousAdd Space] [ContinuousSMul ℝ Space]
    (hp : Broken region path cuts a b) (hab : a ≤ b)
    {first : Space} (hs : segment ℝ first (path a) ⊆ region) :
    ∃ next, Broken region next (insert a cuts) (a - 1) b ∧
      next (a - 1) = first ∧ next b = path b := by
  have hh := broken_line hs a
  let next t := if t ≤ a then line first (path a) a t else path t
  have hl : ∀ t ≤ a, next t = line first (path a) a t := fun t ht => by simp [next, ht]
  have hr : ∀ t, a ≤ t → next t = path t := fun t ht =>
    ht.eq_or_lt.elim (fun h => by simp [next, ← h, line_stop]) (fun h => by simp [next, h.not_ge])
  refine ⟨next, ⟨hh.continuous.if_le hp.continuous continuous_id continuous_const fun _ h =>
      h ▸ line_stop ..,
    fun t ⟨ht, ht'⟩ => (le_total t a).elim (fun h => hl t h ▸ hh.inside ⟨ht, h⟩)
      (fun h => hr t h ▸ hp.inside ⟨h, ht'⟩), ?_⟩,
    (hl _ (by linarith)).trans (line_start ..), hr _ hab⟩
  intro s t hstart hst hend hz
  have hempty : ∀ u ∈ insert a cuts, u ∉ Ioo s t :=
    Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hz)
  obtain ⟨f, heq, hf⟩ : ∃ f, EqOn next f (Icc s t) ∧ segment ℝ (f s) (f t) ⊆ f '' Icc s t := by
    by_cases ht : t ≤ a
    · exact ⟨_, fun u hu => hl u (hu.2.trans ht), hh.chord s t hstart hst ht (by simp [breaks])⟩
    · have hs' : a ≤ s := by grind [hempty a (Finset.mem_insert_self ..)]
      exact ⟨path, fun u hu => hr u (hs'.trans hu.1), hp.chord s t hs' hst hend <| by
        simpa [breaks, Finset.filter_eq_empty_iff] using
          fun u hu => hempty u (Finset.mem_insert_of_mem hu)⟩
  rwa [heq (left_mem_Icc.mpr hst), heq (right_mem_Icc.mpr hst), heq.image_eq]

/-- Every polygonal chain of `len > 0` segments in `region` lifts to a `Broken` path with the same
endpoints and strictly fewer than `len` breakpoints. -/
theorem Segments.broken [ContinuousAdd Space] [ContinuousSMul ℝ Space]
    {len : ℕ} {pts : Fin (len + 1) → Space}
    (hs : Segments region pts) (hp : 0 < len) :
    ∃ path cuts a b, a ≤ b ∧ Broken region path cuts a b ∧
      path a = pts 0 ∧ path b = pts (Fin.last len) ∧ cuts.card < len := by
  induction len with
  | zero => omega
  | succ len ih =>
    rcases eq_or_ne len 0 with rfl | hz
    · exact ⟨_, ∅, 0 - 1, 0, by norm_num, broken_line (hs 0) 0,
        line_start .., line_stop .., by simp⟩
    obtain ⟨path, cuts, a, b, hab, hb, hl, hr, hc⟩ :=
      ih (pts := Fin.tail pts) (fun i => hs i.succ) (by omega)
    obtain ⟨next, hn, hl', hr'⟩ := prepend hb hab (first := pts 0)
      (hl.symm ▸ (hs 0 : segment ℝ (pts 0) (Fin.tail pts 0) ⊆ region))
    exact ⟨_, _, _, _, by linarith, hn, hl', hr'.trans hr,
      (Finset.card_insert_le ..).trans_lt (Nat.succ_lt_succ hc)⟩

end Broken

/-- Inductive polygonal chain of `len` closed segments inside `region` connecting `first` to
`last`. -/
inductive Links (region : Set Space) : ℕ → Space → Space → Prop
  | nil (pt) : Links region 0 pt pt
  | cons {len first next last} (hs : segment ℝ first next ⊆ region)
      (tail : Links region len next last) : Links region (len + 1) first last

/-- Concatenation of polygonal link chains adds their lengths. -/
theorem Links.append {m n : ℕ} {first mid last : Space}
    (hf : Links region m first mid) (hl : Links region n mid last) :
    Links region (m + n) first last := by
  induction hf with
  | nil => simpa
  | cons hs _ ih => simpa [Nat.succ_add] using Links.cons hs (ih hl)

/-- Converting a `Links` chain of length `len` into an indexed `Segments` chain. -/
theorem Links.segments {len : ℕ} {first last : Space} (hh : Links region len first last) :
    ∃ pts : Fin (len + 1) → Space,
      Segments region pts ∧ pts 0 = first ∧ pts (Fin.last len) = last := by
  induction hh with
  | nil pt => exact ⟨fun _ => pt, fun idx => idx.elim0, rfl, rfl⟩
  | cons hs _ ih =>
    obtain ⟨pts, hp, hl, hr⟩ := ih
    exact ⟨Fin.cons _ pts, Fin.cases (by simpa [hl] using hs) fun i => by simpa using hp i,
      Fin.cons_zero .., by simpa using hr⟩

/-- If every break-free subinterval `[s, t] ⊆ [a, b]` admits a link chain of length at most
`factor` from `path s` to `path t`, then `[a, b]` admits a link chain of length at most
`factor * (breaks cuts a b + 1)`. -/
theorem links_of_breaks (factor : ℕ) (hab : a ≤ b)
    (hh : ∀ s t, a ≤ s → s ≤ t → t ≤ b → breaks cuts s t = 0 →
      ∃ len ≤ factor, Links region len (path s) (path t)) :
    ∃ len ≤ factor * (breaks cuts a b + 1), Links region len (path a) (path b) := by
  generalize he : breaks cuts a b = count
  induction count using Nat.strong_induction_on generalizing a b with
  | ind count ih =>
    rcases eq_or_ne count 0 with rfl | hz
    · simpa [he] using hh a b le_rfl hab le_rfl he
    obtain ⟨mid, hmem⟩ := Finset.card_pos.mp (show 0 < breaks cuts a b by omega)
    obtain ⟨hm, hu⟩ := Finset.mem_filter.mp hmem
    have hl := breaks_split_lt cuts hu hm
    obtain ⟨m, hm', hf⟩ := ih _ (by omega) hu.1.le
      (fun s t hs hst ht => hh s t hs hst (ht.trans hu.2.le)) rfl
    obtain ⟨n, hn, hg⟩ := ih _ (by omega) hu.2.le
      (fun s t hs => hh s t (hu.1.le.trans hs)) rfl
    exact ⟨m + n, by nlinarith [Nat.succ_le_of_lt hl], hf.append hg⟩

end Cslib.Polyhedra.Hirsch
