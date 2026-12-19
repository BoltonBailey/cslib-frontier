/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Bands

/-!
# Spine-covering and joint straddler probability bounds

Bounds the covering probabilities of a thinned pin draw along the opposite-direction tests of a
board ledger in [OpenAI2026Hirsch]. Using the extraction error term
`Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.error`, proves both the neutral covering bound
`Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.neutral` (bounded by error plus `band` mass) and the
joint covering-and-straddling bound `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.joint_hit`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.error`: extraction error bound for a fresh draw of
  rate `z` over `K`-key ledger tests.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Pins.extra_hit`: probability that a key set `s` and at least one
  key from a disjoint set `t` succeed simultaneously.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.neutral`: bounds the probability that `draw.thin`
  covers the `(!d)`-test at budget `flat D.max` by `error` plus the pin mass of `band`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.joint_hit`: bounds the probability that `draw.thin`
  both covers the `(!d)`-test at `depth w d D i` and straddles `i` along `d`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.SpineBounds` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

variable {I Ω : Type*} [Fintype Ω] [Fintype I] {p : Law Ω} {pins : Pins p I}

open Classical in
omit [Fintype I] in
/-- Upper bound `t.card * pins.rate * pins.weight s` on the probability that `s` succeeds together
with at least one element of a disjoint set `t`. -/
theorem Pins.extra_hit (pins : Pins p I) (s t : Finset I) (hd : Disjoint t s) :
    p.prob (fun x => s ⊆ pins.success x ∧ ∃ g ∈ t, g ∈ pins.success x) ≤ t.card * pins.rate *
      pins.weight s :=
  pins.extra s t (fun _ h => Finset.disjoint_left.mp hd h)



namespace Board.Ledger

variable {n K : ℕ} {w : Board I n} {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}
  {i j : I} {s : Finset I} {fresh : Pins p I}

open Classical in
/-- Budget `b` augmented by `(K + 2) * D.step` flat units for cut extraction. -/
private def sharp (D : Depths K) (b : Budget) := b + flat ((K + 2) * D.step)

open Classical in
/-- Error bound combining thinned test-capacity leakage and `(K + 1)` ledger discard losses. -/
def error (K : ℕ) (D : Depths K) (M A U z : ℝ) :=
  Trial.Tests.capacity K D.max D.step * U * z ^ K + (K + 1) * loss K M A

variable (L : Ledger gate old area d D M A) (draw : gate.Draw fresh)

open Classical in
include L in
/-- Probability that `draw.thin` covers the sharper test at `sharp D b` without containing any cut
from the ledger book at budget `b` is at most `error`. -/
private theorem extract (hr : r.Finer old) (hi : w.place i ∈ area) {b : Budget}
    (hb : b ≤ flat (D.band + 1)) {U : ℝ}
    (hu : p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (draw.available x)) ≤ U) :
    p.prob (fun x => (r.test area (!d) (sharp D b) i).Covers (draw.thin x) ∧
      ¬∃ s ∈ book gate area d D r i b, s ⊆ draw.thin x) ≤ error K D M A U fresh.rate := by
  let a := fun j => b + flat (j * D.step)
  have zero : a 0 = b := by ext; simp [a, flat]
  have next : ∀ j, a j + flat D.step ≤ a (j + 1) := by
    intro j x
    simp [a, flat, add_mul, add_assoc]
  have bound : ∀ j ≤ K + 2, a j ≤ flat D.max := by
    intro j hj x
    exact Nat.add_le_add (hb x) (Nat.mul_le_mul_right _ hj)
  let paths := fun j => r.test area (!d) (a j) i
  have hs := serves hr i _ _ (bound (K + 1) (by omega)) (next (K + 1)) L.available
  have he := draw.extract hs (r.test area (!d) (flat D.near) i) paths
    (fun j _ => Round.test_mono _ _ _ _ (by rw [zero]; exact le_self_add))
    (fun _ h => h)
    (fun j hj =>
      L.discard (L.bounds _ hr _ hi _ _ (bound _ (by omega)) (next j)) hr hi (Nat.le_succ _))
    ((p.mono fun _ h => hr.test (le_add_self.trans (next (K + 1))) _ h).trans hu)
  change p.prob (fun x => (r.test area (!d) (sharp D b) i).Covers (draw.thin x) ∧
      ¬∃ s ∈ book gate area d D r i (a 0), s ⊆ draw.thin x) ≤ error K D M A U fresh.rate at he
  rwa [zero] at he

open Classical in
include L in
/-- Probability that `draw.thin` covers the `(!d)`-test at `flat D.max` is bounded by `error`
plus the pin mass of `band`. -/
theorem neutral (hr : r.Finer old) (hi : w.place i ∈ area)
    {U : ℝ}
      (hu : p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (draw.available x)) ≤ U) :
    p.prob (fun x => (r.test area (!d) (flat D.max) i).Covers (draw.thin x)) ≤
      error K D M A U fresh.rate + pins.mass (band gate area d D r i) := by
  have hb := (range_depth w d D i).2
  have h := L.extract draw hr hi hb hu
  apply le_trans _ ((p.either _ _).trans (add_le_add h (pins.family (band gate area d D r i))))
  apply p.mono
  intro x hc
  by_cases hh : ∃ s ∈ band gate area d D r i, s ⊆ draw.thin x
  · obtain ⟨s, hs, hh⟩ := hh
    exact .inr ⟨s, hs, hh.trans (draw.pinned x)⟩
  · exact .inl ⟨Round.test_mono _ _ _ _ (fun j => Nat.add_le_add_right (hb j) _) _ hc, hh⟩

open Classical in
include L in
/-- If a non-straddling cut `s` and a ray vertex `j` from `i` both lie in `draw.thin x`, then `j`
shares a board place with some key of `s`. -/
private theorem same_site (hr : r.Finer old) (hs : s ∈ book gate area d D r i (flat D.limit))
    (hn : ¬r.Straddles d s area i) (ho : r.On area d i j) {x : Ω}
    (hx : s ⊆ draw.thin x) (hj : j ∈ draw.thin x) : w.place j ∈ s.image w.place := by
  obtain ⟨path, b, ht, hb, hmiss⟩ := Round.missed_ray ho.info.2.2.1 hn
  have small : b ≤ flat 1 := le_self_add.trans (hb.le.trans (w.ahead_one d i))
  have cost : b + flat D.step ≤ flat D.limit := by
    intro k
    have := small k
    have := D.order
    simp only [Depths.near, flat, Pi.add_apply] at *
    omega
  have hc := hr.test le_rfl _ (ht.carry hmiss (mem.mp hs).2.1 cost)
  obtain ⟨y, hy⟩ := draw.old x
  have pass : draw.thin x ⊆ gate.pass y := Finset.inter_subset_left.trans hy
  obtain ⟨l, hl, hh⟩ := L.available y j ho.info.2.1 (gate.screen _ _ (pass hj))
  obtain ⟨g, hg, hm⟩ := hc l hl
  exact Finset.mem_image.mpr ⟨g, hm, hh g hg (pass (hx hm))⟩

open Classical in
include L in
/-- Bounds the probability that `draw.thin` simultaneously covers the `(!d)`-test at `depth` and
straddles `i` along `d` by `error + err + K * pins.rate * M`. -/
theorem joint_hit (hr : r.Finer old) (hi : w.place i ∈ area) {err U : ℝ}
    (he : pins.mass ((book gate area d D r i (flat D.limit)).filter
      (fun s => r.Straddles d s area i)) ≤ err)
    (hu : p.prob (fun x => (old.test area (!d) (flat D.step) i).Covers (draw.available x)) ≤ U) :
    p.prob (fun x => (r.test area (!d) (depth w d D i) i).Covers (draw.thin x) ∧
      r.Straddles d (draw.thin x) area i) ≤
      error K D M A U fresh.rate + err + K * pins.rate * M := by
  let B := book gate area d D r i (flat D.limit)
  let C := B.filter fun s => r.Straddles d s area i
  let E := fun s x => s ⊆ draw.thin x ∧ r.Straddles d (draw.thin x) area i ∧ ¬r.Straddles d s area i
  have each : ∀ s ∈ B, p.prob (E s) ≤ K * pins.rate * pins.weight s := by
    intro s hs
    let t := Finset.univ.filter fun j => r.On area d i j ∧ w.place j ∈ s.image w.place ∧ j ∉ s
    have dis : Disjoint t s := Finset.disjoint_left.mpr fun _ h => (Finset.mem_filter.mp h).2.2.2
    have card : t.card ≤ K := by
      have eq : (t.image w.place).card = t.card := Finset.card_image_iff.mpr (by
        intro u hu v hv he
        exact (Finset.mem_filter.mp hu).2.1.unique (Finset.mem_filter.mp hv).2.1 he)
      have sub : t.image w.place ⊆ s.image w.place := by
        rintro _ hz
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hz
        exact (Finset.mem_filter.mp hg).2.2.1
      rw [← eq]
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (mem.mp hs).1)
    apply le_trans _ ((pins.extra_hit s t dis).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) pins.pos.le) (pins.positive s).le))
    apply p.mono
    rintro x ⟨hx, ⟨j, hj, ho⟩, hn⟩
    exact ⟨hx.trans (draw.pinned x), j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho,
      L.same_site draw hr hs hn ho hx hj, fun h => hn ⟨j, h, ho⟩⟩, draw.pinned x hj⟩
  have hsum : p.prob (fun x => ∃ s ∈ B, E s x) ≤ K * pins.rate * M := by
    apply ((p.union_finset B E).trans (Finset.sum_le_sum each)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (L.bound hr hi (fun _ => base)).mass
      (mul_nonneg (by positivity) pins.pos.le)
  have hex :=
    L.extract draw hr hi (b := flat D.limit) (fun _ => D.order.2.2.2.1.trans (Nat.le_succ _)) hu
  have hh := (p.either _ _).trans (add_le_add hex ((pins.family C).trans he))
  apply le_trans _ ((p.either _ _).trans (add_le_add hh hsum))
  apply p.mono
  rintro x ⟨hc, ho⟩
  by_cases hs : ∃ s ∈ B, s ⊆ draw.thin x
  swap
  · exact .inl (.inl ⟨Round.test_mono _ _ _ _ (range_depth w d D i).1 _ hc, hs⟩)
  obtain ⟨s, hs, hx⟩ := hs
  by_cases hn : r.Straddles d s area i
  · exact .inl (.inr ⟨s, Finset.mem_filter.mpr ⟨hs, hn⟩, hx.trans (draw.pinned x)⟩)
  · exact .inr ⟨s, hs, hx, ho, hn⟩

end Board.Ledger
end Cslib.Polyhedra.Hirsch.Layer
