/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Endpoints

/-!
# Budget ladders, cut-mass ledgers, and book pair bounds

Defines the depth-budget hierarchy `Board.Depths` (`step`, `low`, `near`, `limit`, `band`, `max`)
and the `Board.Ledger` invariant guaranteeing uniform `Trial.Gates.Bounds` `(M, A)` across all
rounds finer than `old`. Introduces cut books (`Ledger.book`) and bookkeeping bounds (`loss`,
`key`, `beta`), proving ledger construction from covering-probability caps (`Ledger.make`),
non-minimality discard bounds (`Ledger.discard`), and non-`Good` pair-mass bounds (`Ledger.bad`) in
[OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Depths`, `Cslib.Polyhedra.Hirsch.Layer.Board.Depths.low`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Depths.near`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Depths.limit`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Depths.band`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Depths.max`: positive base step depth and derived budget
  thresholds for cut books.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger`: uniform availability and `Trial.Gates.Bounds`
  `(M, A)` for all finer rounds and bounded budgets over `area`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.tests`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.book`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.core`: test packages, cut books at minimal budget
  `flat D.near`, and associated `Trial.Core` instances.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.loss`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.key`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.beta`: per-key non-minimality loss, per-key mass
  bound, and non-`Good` pair-mass bound.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.Depths.order`: ordering inequalities among the `Depths`
  budget levels.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.serves`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.make`: serving witness and construction of a `Ledger`
  from resampling and a covering-probability cap `U`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.mem`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.sub`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.cut`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.positive`: membership, budget contravariance, cut
  validity, and nonnegativity of bookkeeping constants.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.bound`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.discard`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.bad`: mass/key bounds on books, non-minimality discard
  bound `loss`, and non-`Good` pair-mass bound `beta`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Ledger` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

variable {I Ω : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {pins : Pins p I}
  {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} (gate : Trial.Gates pins w.place K gamma alpha)

open Classical in
/-- Base budget quantum `step ≥ 1` generating the ladder of cut-book budgets for cut size `K`. -/
structure Depths (K : ℕ) where
  /-- Fundamental budget step size. -/
  step : ℕ
  /-- The base budget step size is at least `1`. -/
  pos : 1 ≤ step

namespace Depths

variable (D : Depths K)

open Classical in
/-- Lower threshold `(K + 2) * D.step` used to bound non-minimality discard losses. -/
def low := (K + 2) * D.step
open Classical in
/-- Minimal-cut short budget `D.low + 1` used to define cut books. -/
def near := D.low + 1
open Classical in
/-- Top straddler-induction budget `(3 * K + 6) * D.near`. -/
def limit := (3 * K + 6) * D.near
open Classical in
/-- Intermediate budget `D.limit + (K + 2) * D.step` accommodating thinning plateaus. -/
def band := D.limit + (K + 2) * D.step
open Classical in
/-- Maximum short-test budget `D.band + 1 + (K + 2) * D.step` tracked by a `Ledger`. -/
def max := D.band + 1 + (K + 2) * D.step

open Classical in
/-- Basic ordering inequalities relating `step`, `low`, `near`, `limit`, `band`, and `max`. -/
theorem order : D.step ≤ D.low ∧ 1 ≤ D.near ∧ 4 * D.near ≤ D.limit ∧ D.limit ≤ D.band ∧
    D.band < D.max := by
  have h := Nat.mul_le_mul_right D.step (by omega : 1 ≤ K + 2)
  have h' := Nat.mul_le_mul_right D.near (by omega : 4 ≤ 3 * K + 6)
  simp only [low, near, limit, band, max] at *
  omega

end Depths

open Classical in
/-- Ledger invariant on `area`: nonnegativity of `(M, A)`, availability of `old`-test paths for
unscreened keys, and uniform `gate.Bounds` `(M, A)` for cut families of all finer rounds `r` with
budgets `a ≤ flat D.max` and `a + flat D.step ≤ b`. -/
structure Ledger (old : w.Round) (area : Set ℕ) (d : Bool) (D : Depths K) (M A : ℝ) : Prop where
  /-- Nonnegativity of the link parameter `A`. -/
  link : 0 ≤ A
  /-- Nonnegativity of the total cut-mass bound `M`. -/
  mass : 0 ≤ M
  /-- Every unscreened key in `area` has a `flat D.step`-budget `old`-test path whose passing keys
  all lie at its own site. -/
  available : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
    ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g
  /-- Uniform mass and link bounds `(M, A)` on `gate.cuts` for every finer round `r` and valid
  budget pair `(a, b)`. -/
  bounds : ∀ r : w.Round, r.Finer old → ∀ i, w.place i ∈ area → ∀ a b : Budget,
    a ≤ flat D.max → a + flat D.step ≤ b →
    gate.Bounds (gate.cuts (r.test area (!d) a i) (r.test area (!d) b i)) M A

namespace Ledger

variable {gate} {old r q : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}

open Classical in
/-- Packages `r`'s short/long `(!d)`-tests with `old`'s `flat D.step` continuation test inside
`area` (and `{[]}` outside `area`) into a `Trial.Tests w.place D.max D.step`. -/
def tests (hr : r.Finer old) (i : I) (a b : Budget) (he : a ≤ flat D.max)
    (hb : a + flat D.step ≤ b) :
    Trial.Tests w.place D.max D.step :=
  { r.tests area (!d) i a b _ _ he hb with
    next := fun g => if w.place g ∈ area then old.test area (!d) (flat D.step) g else {[]}
    transfer := by
      rintro pre g rest ⟨j, _, ht⟩ s hc hn hg
      have hi := (ht.member (by simp : g ∈ pre ++ g :: rest)).1
      simp only [ite_eq_left hi]
      exact hr.test le_rfl _ (Round.transfers _ hb pre g rest ⟨j, ht⟩ s hc hn hg)
    nextBound := by
      intro g
      split
      · exact fun l ⟨_, _, ht⟩ x => ht.bound x
      · rintro l rfl x
        simp [Trial.keysAt] }

open Classical in
omit [Fintype I] in
/-- Any `old`-availability hypothesis implies that `gate` serves `Ledger.tests`. -/
theorem serves (hr : r.Finer old) (i : I) (a b : Budget) (he : a ≤ flat D.max)
    (hb : a + flat D.step ≤ b)
    (hav : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
      ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g) :
    gate.Serves (tests (area := area) (d := d) hr i a b he hb) := by
  intro x g hh
  simp only [tests]
  split
  · exact hav x g ‹_› hh
  · exact ⟨[], rfl, by simp⟩

open Classical in
/-- Constructs a `Ledger` with bounds `(M, A)` from site-resampling couplings, `old`-availability,
and a uniform upper bound `U` on the covering probability of
`old.test area (!d) (flat D.step) i`. -/
theorem make {U : ℝ} (hg : 0 < gamma) (ha : 0 ≤ alpha) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (change : ∀ z, Nonempty (gate.Resample z))
    (hm : (Trial.Tests.capacity K D.max D.step : ℝ) * U ≤ gamma * M)
    (hl : (Trial.Tests.capacity K D.max D.step : ℝ) *
      (alpha + (K * D.max + D.step + 1) * pins.rate) ≤ gamma * A)
    (hav : ∀ x g, w.place g ∈ area → ¬gate.bad g x →
      ∃ l ∈ old.test area (!d) (flat D.step) g, ∀ j ∈ l, j ∈ gate.pass x → w.place j = w.place g)
    (cap : ∀ i, w.place i ∈ area →
      p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (gate.pass x)) ≤ U) :
    Ledger gate old area d D M A := by
  refine ⟨hA, hM, hav, fun r hr i hi a b he hb => ?_⟩
  apply Trial.Gates.bounds (serves hr i a b he hb hav) hg ha change _ hm hl
  exact (p.mono fun x h => hr.test (le_add_self.trans hb) _ h).trans (cap i hi)

variable {i : I} {f : ℕ} {b : Budget} {s : Finset I}

open Classical in
/-- Cut book at vertex `i` for round `r` and long budget `b`: cuts in `gate.cuts` that cover
`r.test area (!d) b i` and are minimal for `r.test area (!d) (flat D.near) i`. -/
def book (gate : Trial.Gates pins w.place K gamma alpha) (area : Set ℕ) (d : Bool) (D : Depths K)
    (r : w.Round) (i : I) (b : Budget) :=
  gate.cuts (r.test area (!d) (flat D.near) i) (r.test area (!d) b i)

open Classical in
/-- Membership characterization for `Ledger.book`. -/
theorem mem : s ∈ book gate area d D r i b ↔ s.card ≤ K ∧ (r.test area (!d) b i).Covers s ∧
    (r.test area (!d) (flat D.near) i).Minimal s ∧ gate.Possible s := gate.mem_cuts

open Classical in
/-- Enlarging the long budget `b` shrinks the cut book `Ledger.book`. -/
theorem sub {a : Budget} (h : a ≤ b) : book gate area d D r i b ⊆ book gate area d D r i a := by
  intro s hs
  obtain ⟨hk, hc, hm, hp⟩ := mem.mp hs
  exact mem.mpr ⟨hk, Round.test_mono _ _ _ _ h _ hc, hm, hp⟩

open Classical in
/-- Non-minimality discard mass bound `(K + 1) * A * M`. -/
def loss (K : ℕ) (M A : ℝ) := (K + 1) * A * M

open Classical in
/-- Per-key mass bound `(1 + A) * pins.rate`. -/
def key (pins : Pins p I) (A : ℝ) := (1 + A) * pins.rate

open Classical in
/-- Non-`Good` pair-mass bound `2 * M * (K * (key pins A + loss K M A))`. -/
def beta (pins : Pins p I) (K : ℕ) (M A : ℝ) := 2 * M * (K * (key pins A + loss K M A))

open Classical in
/-- The `Trial.Core w.rank` at `i` obtained by specializing `Round.core` to short budget
`D.near` and long budget `f`. -/
def core (area : Set ℕ) (d : Bool) (D : Depths K) (r : w.Round) {i : I} (hi : w.place i ∈ area)
    {f : ℕ} (hf : 2 * D.near ≤ f) := r.core area d D.near f i hi D.order.2.1 hf

open Classical in
/-- Every element of `Ledger.book` at budget `flat f` is a `Cut` of `Ledger.core`. -/
theorem cut (hi : w.place i ∈ area) (hf : 2 * D.near ≤ f)
    (hs : s ∈ book gate area d D r i (flat f)) :
    (core area d D r hi hf).Cut s := ⟨(mem.mp hs).2.1, (mem.mp hs).2.2.1⟩

variable (L : Ledger gate old area d D M A)

open Classical in
include L in
/-- Nonnegativity of `loss K M A`, `key pins A`, and `beta pins K M A` under a `Ledger`. -/
theorem positive : 0 ≤ loss K M A ∧ 0 ≤ key pins A ∧ 0 ≤ beta pins K M A := by
  have := L.link
  have := L.mass
  have := pins.pos
  unfold beta key loss
  constructor
  · positivity
  constructor <;> positivity

open Classical in
include L in
/-- Any cut book of a finer round with budget `b ≥ flat (2 * D.near)` satisfies `gate.Bounds`
`(M, A)`. -/
theorem bound (hr : r.Finer old) (hi : w.place i ∈ area) (hb : flat (2 * D.near) ≤ b) :
    gate.Bounds (book gate area d D r i b) M A := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := D.order
  apply L.bounds r hr i hi
  · exact fun _ => show D.near ≤ D.max by omega
  · apply le_trans _ hb
    intro x
    simp only [Pi.add_apply, flat, Depths.near]
    omega

open Classical in
include L in
/-- In any `(M, A)`-bounded family `B`, the mass of sets failing `(r.test area (!d) (flat f) i)`-
minimality (`D.low ≤ f`) is at most `loss K M A`. -/
theorem discard {B : Finset (Finset I)} (hb : gate.Bounds B M A) (hr : r.Finer old)
    (hi : w.place i ∈ area) (hf : D.low ≤ f) :
    pins.mass (B.filter fun t => ¬(r.test area (!d) (flat f) i).Minimal t) ≤ loss K M A := by
  let paths := fun j => r.test area (!d) (flat ((j + 1) * D.step)) i
  apply le_trans _ (hb.loss L.link paths (by
    intro j hj
    apply Trial.Gates.Bounds.mass (L.bounds r hr i hi _ _ ?_ ?_)
    · have := Nat.mul_le_mul_right D.step (by omega : j + 1 ≤ K + 2)
      exact fun _ => show (j + 1) * D.step ≤ D.max by unfold Depths.max; omega
    · intro x
      simp only [Pi.add_apply, flat, add_mul, one_mul]
      omega))
  apply pins.mass_mono
  intro s hs
  obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨hs, fun hm => hn fun t ht hc =>
    hm _ ht (Round.test_mono _ _ _ _ (fun _ => hf) _ hc)⟩

open Classical in
include L in
/-- For any two subfamilies `B, C` of a cut book at budget `flat f` (`2 * D.near ≤ f`), the pair
mass of non-`Good` pairs in `Ledger.core` is at most `beta pins K M A`. -/
theorem bad (hr : r.Finer old) (hi : w.place i ∈ area) (hf : 2 * D.near ≤ f)
    {B C : Finset (Finset I)} (hB : B ⊆ book gate area d D r i (flat f))
    (hC : C ⊆ book gate area d D r i (flat f)) :
    pins.pairMass B C (fun s t => ¬(core area d D r hi hf).Good s t) ≤ beta pins K M A := by
  let c := core area d D r hi hf
  let list := book gate area d D r i (flat f)
  have hb := L.bound hr hi (show flat (2 * D.near) ≤ flat f from fun _ => hf)
  have hs : ∀ s ∈ list, ∀ g ∈ s, w.place g ∈ area := fun _ h _ hg =>
    Round.keys_inside (c.refines _ (cut hi hf h).1) (cut hi hf h).2 hg
  have hbad := c.bad_pairs pins list L.positive.2.1 L.positive.1
    (fun _ h => (mem.mp h).1) hb.key
    (fun g hg => L.discard hb hr (by obtain ⟨s, h, hg⟩ := hg; exact hs s h g hg) (Nat.le_succ _))
  refine ((pins.pair_mono hB hC (fun _ _ _ _ h => h)).trans hbad).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.mass (by norm_num))
    (mul_nonneg (by positivity) (add_nonneg L.positive.2.1 L.positive.1))

end Ledger
end Cslib.Polyhedra.Hirsch.Layer.Board
