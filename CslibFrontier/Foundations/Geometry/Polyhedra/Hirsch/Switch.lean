/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Ledger

/-!
# Cohort switching and right-endpoint contraction

Implements the switching lemma (`Board.Ledger.shift`) that advances the inductive straddler mass
bound in [OpenAI2026Hirsch]. Defines `close` cuts (cuts in `old`'s `4 * D.near` book hitting the
`d`-ray within `scale / 4` of `i`), shows that a `Good` partner in `close` forces straddling with a
tight right endpoint (`force_charge`), and packages uniformly aligned straddling cuts into `Cohort`
so that `shift` diverts to a linked `d`-shore vertex `y` while strictly shrinking `Round.right`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.close`: cuts in `old`'s `4 * D.near` book containing a
  key on the `d`-ray from `i` at span at least `scale` and distance at most `scale / 4` from `i`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.Cohort`: family of straddling cuts at `i` with span at
  least `scale` whose left and right endpoints pairwise differ by at most `scale / 4`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Pins.retain`: mass retention under filtering a subfamily `B ⊆ C`
  when the rejected part of `C` has mass at most `loss`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.force_charge`: a `Good` partner `s ∈ close` forces a
  cut `t` with `4 * w.num d i ≤ 4 * w.left d t + scale` to straddle `i` in `r` with
  `4 * r.right d t area i ≤ 4 * w.num d i + scale`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.shift`: shifts a sufficiently heavy `Cohort` at `i` to
  a diverted `d`-shore vertex `y` at budget `f - 3 * D.near`, retaining at least
  `pins.mass B / 3 - key - loss - theta` mass while strictly decreasing `r.right`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Switch` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer

variable {I Ω : Type*} [Fintype Ω] {p : Law Ω} {pins : Pins p I}

open Classical in
/-- Subadditivity of `pins.mass` when splitting a family `B` by a predicate `P` and its negation. -/
private theorem Pins.split_mass (pins : Pins p I) (B : Finset (Finset I)) (P : Finset I →
    Prop) [DecidablePred P] :
    pins.mass B ≤ pins.mass (B.filter P) + pins.mass (B.filter fun s => ¬P s) := by
  apply le_trans _ (pins.mass_union ..)
  apply pins.mass_mono
  intro s hs
  simp [hs]
  tauto

open Classical in
/-- Filtering `B ⊆ C` by `P` loses at most `loss` in `pins.mass` whenever `C.filter (¬P ·)` has
mass at most `loss`. -/
theorem Pins.retain (pins : Pins p I) {B C : Finset (Finset I)} (P : Finset I →
    Prop) [DecidablePred P]
    {loss : ℝ} (sub : B ⊆ C) (hb : pins.mass (C.filter fun s => ¬P s) ≤ loss) :
    pins.mass B ≤ pins.mass (B.filter P) + loss :=
  (pins.split_mass B P).trans
    (add_le_add_right ((pins.mass_mono (Finset.filter_subset_filter _ sub)).trans hb) _)

namespace Board.Ledger

variable [Fintype I] {n K : ℕ} {w : Board I n} {gamma alpha : ℝ}
  {gate : Trial.Gates pins w.place K gamma alpha}
  {old r : w.Round} {area : Set ℕ} {d : Bool} {D : Depths K} {M A : ℝ}
  {i y : I} {s t : Finset I} {f scale : ℕ}

open Classical in
/-- Subfamily of `old`'s `4 * D.near`-budget book at `i` whose cuts contain a `d`-ray key `g`
with `w.left d t + scale ≤ w.num d g` and `4 * w.num d g ≤ 4 * w.num d i + scale`. -/
def close (gate : Trial.Gates pins w.place K gamma alpha) (old : w.Round) (area : Set ℕ)
    (d : Bool) (D : Depths K) (i : I) (scale : ℕ) :=
  (book gate area d D old i (flat (4 * D.near))).filter fun t =>
    ∃ g ∈ t, old.On area d i g ∧ w.left d t + scale ≤ w.num d g ∧
      4 * w.num d g ≤ 4 * w.num d i + scale

open Classical in
/-- If `t` lies in both `r`'s and `old`'s `4 * D.near`-books, satisfies
`4 * w.num d i ≤ 4 * w.left d t + scale`, and is `Good` with some `s ∈ close`, then `t` straddles
`i` in `r` with `4 * r.right d t area i ≤ 4 * w.num d i + scale`. -/
theorem force_charge (hr : r.Finer old) (hi : w.place i ∈ area) (hscale : 0 < scale)
    (ht : t ∈ book gate area d D r i (flat (4 * D.near)))
    (ht' : t ∈ book gate area d D old i (flat (4 * D.near)))
    (hs : s ∈ close gate old area d D i scale) (hleft : 4 * w.num d i ≤ 4 * w.left d t + scale)
    (hg : (core area d D old hi (by omega : 2 * D.near ≤ 4 * D.near)).Good t s) :
    r.Straddles d t area i ∧ 4 * r.right d t area i ≤ 4 * w.num d i + scale := by
  obtain ⟨hs, g, hgs, ho, h₁, h₂⟩ := Finset.mem_filter.mp hs
  have hH := D.order.2.1
  have hf : 2 * D.near ≤ 4 * D.near := by omega
  let c := core area d D old hi hf
  have newer : c.Newer t s := by
    rcases hg.order (cut hi hf ht') (cut hi hf hs) with hh | hh
    · exact hh
    · have := Round.newer_left (cut hi hf hs) hh
      omega
  obtain ⟨l, b, hp, hb, hh⟩ := r.trace ho.info.2.2.1
  have hit : Trial.Hit t l := by
    by_contra miss
    have small : b ≤ flat 1 := le_self_add.trans (hb.le.trans (w.ahead_one d i))
    have cost : b + flat D.near ≤ flat (4 * D.near) := by
      intro x
      have := small x
      simp only [flat, Pi.add_apply] at *
      omega
    have cover := hr.test le_rfl _ (hp.carry miss (mem.mp ht).2.1 cost)
    obtain ⟨j, hj⟩ := (c.refines _ (cut hi hf ht').1).nonempty c.inhabited
    exact (c.falls.older cover (hg.2.2 g hgs) j hj).not_gt ((newer.2.2 j hj).2 g hgs)
  obtain ⟨j, hj, hjt⟩ := hit
  obtain ⟨ho', hle⟩ := hh j hj
  have hnum : w.num d j ≤ w.num d g := Nat.div_le_div_right hle
  have := ho'.right_le hjt
  exact ⟨⟨j, hjt, ho'⟩, by omega⟩

open Classical in
/-- A cohort of cuts straddling `i` at scale `scale`: each cut has span at least `scale`, and
any two cuts in `B` have left endpoints and right endpoints within `scale / 4`. -/
def Cohort (area : Set ℕ) (d : Bool) (r : w.Round) (i : I) (scale : ℕ)
    (B : Finset (Finset I)) :=
  (∀ s ∈ B, r.Straddles d s area i ∧ w.left d s + scale ≤ r.right d s area i) ∧
  ∀ s ∈ B, ∀ t ∈ B, 4 * w.left d s ≤ 4 * w.left d t + scale ∧
    4 * r.right d t area i ≤ 4 * r.right d s area i + scale

open Classical in
/-- Constant budgets `flat` are monotone in their value. -/
private theorem flat_le_flat {a b : ℕ} (h : a ≤ b) : flat a ≤ flat b := fun _ => h

variable (L : Ledger gate old area d D M A)

open Classical in
include L in
/-- Cohort-switching step: given a heavy `Cohort` `B` at `i` and a linked predicate `P` along
which `theta ≤ pins.mass (close ...)` is invariant, diverts to a `d`-shore vertex `y ∈ area` and
subcohort `C ⊆ B` in `y`'s `(f - 3 * D.near)`-book retaining at least
`pins.mass B / 3 - key - loss - theta` mass while strictly shrinking `r.right` on every `t ∈ C`. -/
theorem shift (hr : r.Finer old) (hi : w.place i ∈ area) (hf : 9 * D.near ≤ f)
    {B : Finset (Finset I)} (hB : B ⊆ book gate area d D r i (flat f))
    (hc : Cohort area d r i scale B)
    (hscale : 0 < scale) {theta : ℝ} (hth : 0 < theta) (hbeta : 3 * beta pins K M A < theta ^ 2)
    (hm : 3 * (theta + loss K M A) ≤ pins.mass B)
    {P : I → Prop} (link : r.Links d P)
    (stable : ∀ u y, w.place u ∈ area → w.place y ∈ area → P u → P y →
      theta ≤ pins.mass (close gate old area d D u scale) →
        theta ≤ pins.mass (close gate old area d D y scale)) :
    ∃ y C, w.place y ∈ area ∧ w.Shore d y ∧ C ⊆ B ∧
      C ⊆ book gate area d D r y (flat (f - 3 * D.near)) ∧
      pins.mass B / 3 ≤ pins.mass C + key pins A + loss K M A + theta ∧
      ∀ t ∈ C, r.Straddles d t area y ∧ r.right d t area y < r.right d t area i := by
  have hH := D.order.2.1
  have hf' : 2 * D.near ≤ f := by omega
  let c := core area d D r hi hf'
  have bound := L.bound hr hi (flat_le_flat hf')
  have big : 3 * beta pins K M A < (pins.mass B) ^ 2 := by
    nlinarith only [hbeta, hm, hth, L.positive.1]
  obtain ⟨s, hs, hheavy⟩ :=
    (c.heavy pins B (fun t ht => cut hi hf' (hB ht)) (L.bad hr hi hf' hB hB) big).1
  let older := B.filter (c.Newer s)
  have sub : older ⊆ book gate area d D r i (flat f) := (Finset.filter_subset ..).trans hB
  have sc := cut hi hf' (hB hs)
  obtain ⟨u, hus, hu, heu⟩ := (hc.1 s hs).1.endpoint
  have pu : P u := by obtain ⟨v, _, _, hv, he⟩ := hu; exact he ▸ link.east _ hv
  let keep := fun j t => (old.test area (!d) (flat D.near) j).Minimal t
  have hloss : ∀ j, w.place j ∈ area →
      pins.mass ((book gate area d D r i (flat f)).filter fun t => ¬keep j t) ≤ loss K M A :=
    fun _ hj => L.discard bound (.refl old) hj (Nat.le_succ _)
  have east : theta ≤ pins.mass (close gate old area d D u scale) := by
    have err := pins.retain (keep u) sub (hloss u hu.info.2.1)
    have incl : older.filter (keep u) ⊆ close gate old area d D u scale := by
      intro t ht
      obtain ⟨ht, hkm⟩ := Finset.mem_filter.mp ht
      obtain ⟨ht, hn⟩ := Finset.mem_filter.mp ht
      obtain ⟨hk, _, _, hp⟩ := mem.mp (hB ht)
      have cov := hr.test (flat_le_flat (by omega : 4 * D.near ≤ f - D.near)) _ (hn.2.2 u hus).1
      obtain ⟨g, hg, ho, he⟩ := (hc.1 t ht).1.endpoint
      have hlt := Round.newer_right hn (hc.1 t ht).1
      have ho' := hr.on (ho.later hu.info.2.2.1 (by omega))
      have h₁ := (hc.1 t ht).2
      have h₂ := (hc.2 s hs t ht).2
      exact Finset.mem_filter.mpr ⟨mem.mpr ⟨hk, cov, hkm, hp⟩, g, hg, ho', by omega, by omega⟩
    linarith only [err, hheavy, hm, pins.mass_mono incl]
  have sh := c.refines _ sc.1
  obtain ⟨_, g, hgs, hgw, heg⟩ := Round.west hi (fun _ => hH) sh
  obtain ⟨pre, rest, ⟨j, _, htrip⟩, hn⟩ := sc.2.essential sh hgs
  obtain ⟨y, l, py, hy, he, hpath, hl⟩ := link.divert htrip hgw
  have hey : w.num d y = w.left d s := ((w.same d y g).mpr he).trans heg
  have hyi := he.symm ▸ Round.keys_inside sh sc.2 hgs
  have hybit := stable u y hu.info.2.1 hyi pu py east
  let free := older.filter (y ∉ ·)
  let both := free.filter (keep y)
  have err₁ : pins.mass older ≤ pins.mass free + key pins A :=
    pins.retain (fun t => y ∉ t) sub (by simpa only [not_not, key] using bound.key y)
  have err₂ : pins.mass free ≤ pins.mass both + loss K M A :=
    pins.retain (keep y) ((Finset.filter_subset ..).trans sub) (hloss y hyi)
  have moved : ∀ t ∈ both, t ∈ book gate area d D r y (flat (f - 3 * D.near)) ∧
      t ∈ book gate area d D old y (flat (4 * D.near)) := by
    intro t h
    obtain ⟨⟨⟨ht, hnew⟩, hyt⟩, hkm⟩ := by
      simpa only [both, free, older, Finset.mem_filter] using h
    obtain ⟨hk, hcov, _, hp⟩ := mem.mp (hB ht)
    have miss := hnew.2.1.missed ⟨j, htrip⟩ hn
    have avoid : ¬Trial.Hit t l := by
      rintro ⟨v, hv, hvt⟩
      rcases List.mem_append.mp (hl hv) with hv | hv
      · exact miss ⟨v, hv, hvt⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact Finset.disjoint_left.mp hnew.1.1 hgs hvt
        · exact hyt hvt
    have cost : flat D.near + flat 1 + flat (f - 3 * D.near) ≤ flat f :=
      fun _ => by simp only [flat, Pi.add_apply]; omega
    have cov := hpath.carry avoid hcov cost
    exact ⟨mem.mpr ⟨hk, cov, fun a ha hh => hkm _ ha (hr.test le_rfl _ hh), hp⟩,
      mem.mpr ⟨hk, hr.test (flat_le_flat (by omega : 4 * D.near ≤ f - 3 * D.near)) _ cov,
        hkm, hp⟩⟩
  let c' := core area d D old hyi (by omega : 2 * D.near ≤ 4 * D.near)
  let good := fun t => ∃ a ∈ close gate old area d D y scale, c'.Good t a
  let C := both.filter good
  have err₃ : pins.mass both ≤ pins.mass C + theta := by
    apply pins.retain good Finset.Subset.rfl
    have hb := L.bad (.refl old) hyi (by omega : 2 * D.near ≤ 4 * D.near)
      (fun _ h => (moved _ h).2)
      (show close gate old area d D y scale ⊆ _ from Finset.filter_subset ..)
    have hexc := (pins.pair_exception (P := fun t a => ¬c'.Good t a) both _).trans hb
    have hhx : pins.mass (both.filter fun t => ¬good t) *
        pins.mass (close gate old area d D y scale) ≤ beta pins K M A :=
      (mul_le_mul_of_nonneg_right
        (pins.mass_mono fun t ht => by simpa [good] using ht) (pins.mass_nonneg _)).trans hexc
    by_contra! hh
    have low := ((mul_lt_mul_of_pos_right hh hth).trans_le
      (mul_le_mul_of_nonneg_left hybit (le_trans hth.le hh.le))).trans_le hhx
    nlinarith only [low, hbeta, L.positive.2.2]
  have sub' : C ⊆ older :=
    (Finset.filter_subset ..).trans ((Finset.filter_subset ..).trans (Finset.filter_subset ..))
  refine ⟨y, C, hyi, hy, sub'.trans (Finset.filter_subset ..),
    fun _ h => (moved _ (Finset.mem_filter.mp h).1).1, by linarith only [hheavy, err₁, err₂, err₃],
    fun t ht => ?_⟩
  obtain ⟨ht', hnew⟩ := Finset.mem_filter.mp (sub' ht)
  obtain ⟨ht, a, ha, hg⟩ := Finset.mem_filter.mp ht
  obtain ⟨hmt, ho⟩ := moved t ht
  have hleft := (hc.2 s hs t ht').1
  obtain ⟨hh, hnear⟩ := force_charge hr hyi hscale
    (Ledger.sub (flat_le_flat (by omega : 4 * D.near ≤ f - 3 * D.near)) hmt) ho ha (by omega) hg
  have hlt := Round.newer_right hnew (hc.1 t ht').1
  have hgap := (hc.1 s hs).2
  exact ⟨hh, by omega⟩

end Board.Ledger
end Cslib.Polyhedra.Hirsch.Layer
