/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Straddlers

/-!
# Persistent cut bands and barrier extraction

Defines the shifted depth budget `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.depth` and the
corresponding cut family `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.band` in the layered board
construction of [OpenAI2026Hirsch]. Non-straddling cuts that are minimal at the terminal vertex of
a ray persist along the entire ray, enabling `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.barriers`
to extract a heavy subfamily of cuts strictly outranking a witness cut `t`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.depth`: shifted budget `flat D.band + w.ahead d i`
  for a vertex `i` in direction `d`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.band`: ledger book of cuts at `i` with budget
  `depth w d D i`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.missed_ray`: a `d`-ray from `i` to `j` can be traced
  by a trip avoiding any cut `s` that does not straddle `i`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.range_depth`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.base`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.band_sub`: basic budget bounds and inclusion of `band`
  in the `flat D.limit` book.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.barriers`: extracts a witness cut `t` in `band` and a
  heavy subfamily `B` persisting along all `d`-rays from `i` whose cuts strictly outrank `t`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Bands` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

variable {I Ω : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {pins : Pins p I}
  {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}
  {i j : I} {s : Finset I}

open Classical in
omit [Fintype I] in
/-- Every vertex `i` in `area` reaches a farthest vertex `j` in `area` along a `d`-ray. -/
private theorem Ray.last [Finite I] (hi : w.place i ∈ area) :
    ∃ j, w.place j ∈ area ∧ w.Ray area d i j ∧
      ∀ g, w.place g ∈ area → w.Ray area d i g → w.Ray area d g j := by
  let := Fintype.ofFinite I
  let keys := Finset.univ.filter fun g => w.place g ∈ area ∧ w.Ray area d i g
  have ne : keys.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi,.self⟩⟩
  obtain ⟨j, hj, hm⟩ := keys.exists_max_image (w.loc d) ne
  obtain ⟨_, hj, hr⟩ := Finset.mem_filter.mp hj
  exact ⟨j, hj, hr, fun g hg ht =>
    ht.ordered hr (hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg, ht⟩))⟩

open Classical in
omit [Fintype I] in
/-- If `s` does not straddle `i` in direction `d`, any `d`-ray from `i` to `j` admits a trip
avoiding `s` with complementary ahead-budget. -/
theorem Round.missed_ray (hr : w.Ray area d i j) (hn : ¬r.Straddles d s area i) :
    ∃ path b, r.Trip area i j b path ∧ b + w.ahead d j = w.ahead d i ∧ ¬Trial.Hit s path := by
  obtain ⟨l, b, ht, hb, hh⟩ := r.trace hr
  exact ⟨l, b, ht, hb, fun ⟨g, hg, hm⟩ => hn ⟨g, hm, (hh _ hg).1⟩⟩

namespace Ledger

open Classical in
/-- Shifted depth budget `flat D.band + w.ahead d i` at vertex `i` in direction `d`. -/
def depth (w : Board I n) (d : Bool) (D : Depths K) (i : I) := flat D.band + w.ahead d i

open Classical in
/-- Ledger book of cuts at vertex `i` evaluated at budget `depth w d D i`. -/
def band (gate : Trial.Gates pins w.place K gamma alpha) (area : Set ℕ) (d : Bool) (D : Depths K)
    (r : w.Round) (i : I) := book gate area d D r i (depth w d D i)

open Classical in
omit [Fintype I] in
/-- The shifted budget `depth w d D i` lies between `flat D.band` and `flat (D.band + 1)`. -/
theorem range_depth (w : Board I n) (d : Bool) (D : Depths K) (i : I) :
    flat D.band ≤ depth w d D i ∧ depth w d D i ≤ flat (D.band + 1) :=
  ⟨le_self_add, fun _ => Nat.add_le_add_left (w.ahead_one d i _) _⟩

open Classical in
/-- Twice the near depth `D.near` is at most the limit depth `D.limit`. -/
theorem base : 2 * D.near ≤ D.limit := by have := D.order; omega

open Classical in
/-- Every cut in `band` at `i` belongs to the ledger book at budget `flat D.limit`. -/
theorem band_sub : band gate area d D r i ⊆ book gate area d D r i (flat D.limit) :=
  Ledger.sub ((show flat D.limit ≤ flat D.band from fun _ => D.order.2.2.2.1).trans
    (range_depth w d D i).1)

open Classical in
/-- A non-straddling cut in `band` at `i` that is minimal at a further ray vertex `j` persists in
`band` at every intermediate vertex `g` along the ray. -/
private theorem persists (hs : s ∈ band gate area d D r i) (hn : ¬r.Straddles d s area i)
    (hm : (r.test area (!d) (flat D.low) j).Minimal s) {g : I}
    (hg : w.Ray area d i g) (hj : w.Ray area d g j) : s ∈ band gate area d D r g := by
  obtain ⟨hk, hc, _, hp⟩ := mem.mp hs
  obtain ⟨l, b, ht, hb, hmiss⟩ := Round.missed_ray hg hn
  have cost : b + depth w d D g ≤ depth w d D i := by unfold depth; rw [add_left_comm, hb]
  refine mem.mpr ⟨hk, ht.carry hmiss hc cost, fun t hts hc => ?_, hp⟩
  have miss : ¬r.Straddles d t area g := fun ⟨v, hv, ho⟩ => hn ⟨v, hts.subset hv, ho.extend hg⟩
  obtain ⟨l, b, ht, hb, hmiss⟩ := Round.missed_ray hj miss
  apply hm t hts
  apply ht.carry hmiss hc
  have small : b ≤ flat 1 := le_self_add.trans (hb.le.trans (w.ahead_one d g))
  intro x
  have := small x
  simp only [Pi.add_apply, flat, Depths.near] at *
  omega

variable (L : Ledger gate old area d D M A)

open Classical in
include L in
/-- Extracts a subfamily `B ⊆ band` at `i` that persists along every `d`-ray from `i` in `area`,
losing at most `err + loss K M A` in pin mass. -/
private theorem common (hr : r.Finer old) (hi : w.place i ∈ area) {err : ℝ}
    (he : pins.mass ((book gate area d D r i (flat D.limit)).filter
      (fun s => r.Straddles d s area i)) ≤ err) :
    ∃ B ⊆ band gate area d D r i,
      pins.mass (band gate area d D r i) ≤ pins.mass B + err + loss K M A ∧
      ∀ g, w.place g ∈ area → w.Ray area d i g → B ⊆ band gate area d D r g := by
  obtain ⟨j, hj, hij, hh⟩ := Ray.last (d := d) hi
  let free := (band gate area d D r i).filter fun s => ¬r.Straddles d s area i
  let keep := (r.test area (!d) (flat D.low) j).Minimal
  let B := free.filter keep
  have sub : free ⊆ band gate area d D r i := Finset.filter_subset ..
  have first : pins.mass (band gate area d D r i) ≤ pins.mass free + err := by
    apply pins.retain (fun s => ¬r.Straddles d s area i) band_sub
    simpa only [not_not] using he
  have hb := L.bound hr hi (show flat (2 * D.near) ≤ flat D.limit from fun _ => base)
  have second := pins.retain keep (sub.trans band_sub) (L.discard hb hr hj le_rfl)
  refine ⟨B, (Finset.filter_subset ..).trans sub, by unfold B; linarith, ?_⟩
  intro g hg ht s hs
  obtain ⟨hs, hm⟩ := Finset.mem_filter.mp hs
  obtain ⟨hs, hn⟩ := Finset.mem_filter.mp hs
  exact persists hs hn hm ht (hh _ hg ht)

open Classical in
include L in
/-- Under small straddler mass and large `band` mass, extracts a cut `t ∈ band` and a persistent
subfamily `B` of mass at least `b / 4` whose nonempty cuts strictly outrank every key in `t`. -/
theorem barriers (hr : r.Finer old) (hi : w.place i ∈ area) {err b : ℝ}
    (he : pins.mass ((book gate area d D r i (flat D.limit)).filter
      (fun s => r.Straddles d s area i)) ≤ err)
    (hb : b ≤ pins.mass (band gate area d D r i)) (hpos : 0 < b) (herr : err + loss K M A ≤ b / 4)
    (hbeta : 12 * beta pins K M A < b ^ 2) :
    ∃ t ∈ band gate area d D r i, ∃ B, b / 4 ≤ pins.mass B ∧
      (∀ g, w.place g ∈ area → w.Ray area d i g → B ⊆ band gate area d D r g) ∧
      ∀ s ∈ B, s.Nonempty ∧ ∀ g ∈ s, ∀ j ∈ t, w.rank j < w.rank g := by
  obtain ⟨C, hC, hm, hall⟩ := L.common hr hi he
  have big : 3 * beta pins K M A < (pins.mass C) ^ 2 := by nlinarith
  let c := core area d D r hi (base (D := D))
  have sub := hC.trans band_sub
  have hs : ∀ s ∈ C, c.Cut s := fun _ h => cut hi base (sub h)
  obtain ⟨t, ht, hh⟩ := (c.heavy pins C hs (L.bad hr hi base sub sub) big).2
  refine ⟨t, hC ht, _, le_trans (by linarith) hh.le, fun g hg ht =>
    (Finset.filter_subset ..).trans (hall g hg ht), ?_⟩
  intro s h
  obtain ⟨h, hn⟩ := Finset.mem_filter.mp h
  exact ⟨(c.refines _ (hs _ h).1).nonempty c.inhabited, fun g hg => (hn.2.2 g hg).2⟩

end Ledger
end Cslib.Polyhedra.Hirsch.Layer.Board
