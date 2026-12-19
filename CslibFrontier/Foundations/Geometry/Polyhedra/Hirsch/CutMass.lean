/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.CutSearch

/-!
# Pin-weight mass of cut families and screened gates

Connects cut multiplicity bounds from `CutSearch` to pin-weight sums (`Pins.mass`). Proves the
finite-index union and multiplicity inequalities for `Law` (`Law.union_finset`, `Law.multiplicity`),
establishes basic properties and extra-pin bounds for `Pins.mass` (`Pins.extra`), introduces the
screened-gate interface `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates` (`Serves`, `ListAt`), and bounds
`gamma * pins.mass family` in terms of `Tests.capacity K e d` times the probability of an implied
event (`ListAt.estimate`, `ListAt.bound`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Pins.mass`: total pin weight `∑ s ∈ family, pins.weight s` of a
  finite family of pin sets.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates`: screened subset `pass : Ω → Finset I` of successful
  pins avoiding per-key bad events, with lower-bounded pass probability and upper-bounded bad-event
  conditional probability.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Serves`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.ListAt`: compatibility of `Gates` with a `Tests` system
  and predicate for a family of passing listed cuts.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Law.union_finset`,
  `Cslib.Polyhedra.Hirsch.Layer.Law.multiplicity`: finset union bound and `M`-multiplicity sum
  bound for `Law.prob`.
* `Cslib.Polyhedra.Hirsch.Layer.Pins.mass_nonneg`, `Cslib.Polyhedra.Hirsch.Layer.Pins.mass_mono`,
  `Cslib.Polyhedra.Hirsch.Layer.Pins.mass_split`, `Cslib.Polyhedra.Hirsch.Layer.Pins.extra`:
  nonnegativity, monotonicity, predicate splitting, and extra-pin probability bound.
* `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.Serves.available`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.ListAt.sub`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.ListAt.estimate`,
  `Cslib.Polyhedra.Hirsch.Layer.Trial.Gates.ListAt.bound`: availability of `gate.pass x` and
  capacity-controlled pin-mass bounds for families of listed cuts.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.CutMass` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

variable {Ω I Z : Type*} [Fintype Ω] {p : Law Ω}

namespace Law

open Classical in
/-- Union bound over a finite index set `s : Finset I` under `p`. -/
theorem union_finset (p : Law Ω) (s : Finset I) (e : I → Ω → Prop) :
    p.prob (fun x => ∃ i ∈ s, e i x) ≤ ∑ i ∈ s, p.prob (e i) := by
  have hh := p.union (fun i : ↥s => e i.val)
  rw [Finset.sum_coe_sort s (fun i => p.prob (e i))] at hh
  simpa only [Subtype.exists, exists_prop] using hh

open Classical in
/-- Sum of event probabilities over `s` equals the expectation of the number of events occurring. -/
private theorem count (p : Law Ω) (s : Finset I) (e : I → Ω → Prop) :
    ∑ i ∈ s, p.prob (e i) = p.mean (fun x => ((s.filter (fun i => e i x)).card : ℝ)) := by
  simp_rw [← mean_ind]
  rw [← mean_sum]
  apply p.mean_congr
  intro x
  simp [ind]

open Classical in
/-- If at most `M` events from `{e i | i ∈ s}` occur at any outcome `x` and each implies `event`,
then `∑ i ∈ s, p.prob (e i) ≤ M * p.prob event`. -/
theorem multiplicity (p : Law Ω) (s : Finset I) (e : I → Ω → Prop) (event : Ω → Prop) {M : ℕ}
    (hb : ∀ x, (s.filter (fun i => e i x)).card ≤ M)
    (he : ∀ i ∈ s, ∀ x, e i x → event x) :
    ∑ i ∈ s, p.prob (e i) ≤ M * p.prob event := by
  rw [count, ← mean_ind, ← mean_scale]
  apply p.mean_mono
  intro x
  by_cases hx : event x
  · simpa [ind, hx] using hb x
  · have hzero : s.filter (fun i => e i x) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i hi hh => hx (he i hi x hh))
    simp [ind, hx, hzero]

end Law

namespace Pins

variable (pins : Pins p I)

open Classical in
/-- Total pin weight `∑ s ∈ family, pins.weight s` of a finite family of pin sets. -/
def mass (family : Finset (Finset I)) := ∑ s ∈ family, pins.weight s

open Classical in
/-- Every family of pin sets has nonnegative total pin mass. -/
theorem mass_nonneg (family : Finset (Finset I)) : 0 ≤ pins.mass family :=
  Finset.sum_nonneg fun _ _ => (pins.positive _).le

open Classical in
/-- Total pin mass is monotone under family inclusion. -/
theorem mass_mono {a b : Finset (Finset I)} (h : a ⊆ b) : pins.mass a ≤ pins.mass b :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => (pins.positive _).le

open Classical in
/-- Splitting a family by a decidable predicate partitions its total pin mass. -/
theorem mass_split (s : Finset (Finset I)) (P : Finset I → Prop) [DecidablePred P] :
    pins.mass (s.filter P) + pins.mass (s.filter fun t => ¬P t) = pins.mass s :=
  Finset.sum_filter_add_sum_filter_not ..

open Classical in
/-- Probability that `s` and at least one disjoint extra pin from `a` all succeed is at most
`a.card * pins.rate * pins.weight s`. -/
theorem extra (s a : Finset I) (hn : ∀ i ∈ a, i ∉ s) :
    p.prob (fun x => s ⊆ pins.success x ∧ ∃ i ∈ a, i ∈ pins.success x) ≤
      a.card * pins.rate * pins.weight s := by
  calc
    _ ≤ p.prob (fun x => ∃ i ∈ a, insert i s ⊆ pins.success x) :=
      p.mono (fun _ ⟨hs, i, hi, hm⟩ => ⟨i, hi, Finset.insert_subset hm hs⟩)
    _ ≤ ∑ i ∈ a, p.prob (fun x => insert i s ⊆ pins.success x) := p.union_finset ..
    _ = ∑ _ ∈ a, pins.rate * pins.weight s := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [pins.prob, Finset.card_insert_of_notMem (hn i hi), pow_succ']
      rfl
    _ = _ := by simp [mul_assoc]

end Pins

namespace Trial

variable {place : I → Z} {K e d : ℕ} {tests : Tests place e d}

open Classical in
/-- Screened pin-gate structure selecting a passing subset `pass x ⊆ pins.success x` free of
per-key bad events, with pass probability at least `gamma * pins.weight s` for realizable sets of
size `≤ K` and conditional bad-event probability at most `alpha`. -/
structure Gates (pins : Pins p I) (place : I → Z) (K : ℕ) (gamma alpha : ℝ) where
  /-- Random set of keys passing the gate at outcome `x`. -/
  pass : Ω → Finset I
  /-- Every passing key is a successful pin. -/
  pinned : ∀ x, pass x ⊆ pins.success x
  /-- Per-key bad event excluded by the gate. -/
  bad : I → Ω → Prop
  /-- Passing keys never suffer their bad event. -/
  screen : ∀ x g, g ∈ pass x → ¬bad g x
  /-- Every realizable set `s` of size `≤ K` passes with probability at least
  `gamma * pins.weight s`. -/
  possible : ∀ s : Finset I, s.card ≤ K → (∃ x, s ⊆ pass x) →
    gamma * pins.weight s ≤ p.prob (fun x => s ⊆ pass x)
  /-- Whenever `g ∈ pass x` and `s ⊆ pass x` has size `≤ K`, `pins.given (bad g) s ≤ alpha`. -/
  compatible : ∀ x g, g ∈ pass x → ∀ s ⊆ pass x, s.card ≤ K → pins.given (bad g) s ≤ alpha

namespace Gates

variable {pins : Pins p I} {gamma alpha : ℝ} (gate : Gates pins place K gamma alpha)

open Classical in
/-- Gate `gate` serves `tests` if whenever `¬gate.bad g x`, there is a continuation path in
`tests.next g` whose passing keys all share `place g`. -/
def Serves (tests : Tests place e d) :=
  ∀ x g, ¬gate.bad g x → ∃ path ∈ tests.next g, ∀ j ∈ path, j ∈ gate.pass x → place j = place g

open Classical in
/-- When `gate.Serves tests`, every passing set `gate.pass x` is available for `tests`. -/
theorem Serves.available {gate : Gates pins place K gamma alpha} (hs : gate.Serves tests) (x : Ω) :
    tests.Available (gate.pass x) := fun g hg => hs x g (gate.screen _ _ hg)

open Classical in
/-- Family `family` consists of cuts that are listed for `(tests, K)` and each realizable inside
`gate.pass x` for some outcome `x`. -/
def ListAt (tests : Tests place e d) (family : Finset (Finset I)) :=
  ∀ s ∈ family, tests.Listed K s ∧ ∃ x, s ⊆ gate.pass x

variable {gate} {family : Finset (Finset I)}

open Classical in
/-- Any subfamily of a `ListAt` family is again `ListAt`. -/
theorem ListAt.sub {sub : Finset (Finset I)} (hl : gate.ListAt tests family) (hs : sub ⊆ family) :
    gate.ListAt tests sub := fun s hh => hl s (hs hh)

open Classical in
/-- Coupled pin-mass bound: under an auxiliary law `q` lifting to `Ω` via `original`, if every
`s ∈ family` hits with probability at least `gamma * pins.weight s` and forces `s ⊆ gate.pass
(original x)` and `event x`, then `gamma * pins.mass family ≤ capacity K e d * q.prob event`. -/
theorem ListAt.estimate {Γ : Type*} [Fintype Γ] (hl : gate.ListAt tests family)
    (hs : gate.Serves tests)
    (q : Law Γ) (original : Γ → Ω) (hit : Finset I → Γ → Prop) (event : Γ → Prop)
    (lower : ∀ s ∈ family, gamma * pins.weight s ≤ q.prob (hit s))
    (pass : ∀ s ∈ family, ∀ x, hit s x → s ⊆ gate.pass (original x))
    (implies : ∀ s ∈ family, ∀ x, hit s x → event x) :
    gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) * q.prob event := by
  rw [Pins.mass, Finset.mul_sum]
  apply (Finset.sum_le_sum lower).trans
  apply q.multiplicity _ _ _ _ implies
  intro x
  apply (hs.available (original x)).multiplicity
  intro s hh
  obtain ⟨hf, hx⟩ := Finset.mem_filter.mp hh
  exact ⟨(hl _ hf).1, pass s hf x hx⟩

open Classical in
/-- Pin-mass bound under `p`: if every passing realization of `s ∈ family` implies `event`, then
`gamma * pins.mass family ≤ capacity K e d * p.prob event`. -/
theorem ListAt.bound (hl : gate.ListAt tests family) (hs : gate.Serves tests) (event : Ω → Prop)
    (implies : ∀ s ∈ family, ∀ x, s ⊆ gate.pass x → event x) :
    gamma * pins.mass family ≤ (Tests.capacity K e d : ℝ) * p.prob event :=
  hl.estimate hs p id (fun s x => s ⊆ gate.pass x) event
    (fun s hf => gate.possible _ (hl s hf).1.1 (hl s hf).2) (fun _ _ _ h => h) implies

end Gates
end Trial
end Cslib.Polyhedra.Hirsch.Layer
