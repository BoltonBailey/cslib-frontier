/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.SpineBounds

/-!
# Direction switching and iterated covering contraction

Develops the direction-reversal mechanism for board rounds in [OpenAI2026Hirsch]. Defines the flat
covering event `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Cover`, proves reduction along linked
predicates and the escape lemma across finer rounds, and packages the switching hypotheses in
`Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.Switched` to iterate covering-probability contraction
in the reversed direction `d`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Cover`: event that `a x` covers the `d`-test from `i`
  at flat budget `flat R`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.Switched`: bundled ledger, refinement, straddler,
  band-mass, and shared-event independence hypotheses for direction switching.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Links.reduce`: reduces the covering probability at
  budget `2 + R` to `2 * pins.rate` plus a uniform bound on linked `d`-shore vertices.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Finer.escape`: a `d`-cover in a finer round `q`
  combined with a missed `(!d)`-test in `r` yields a shorter `d`-cover from some key of a `(!d)`
  cut `t`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Ledger.Switched.iterate`: iterates the directional
  contraction `j` times to bound `p.prob (q.Cover area d (j * (2 + D.max)) a i)` by
  `t / 2 + (K * v) ^ j`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Direction` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

variable {I Ω : Type*} [Fintype Ω] {p : Law Ω} {pins : Pins p I} {n K : ℕ} {w : Board I n}
  {q r : w.Round} {area : Set ℕ} {d : Bool} {P : I → Prop} {i : I} {a : Ω → Finset I}

namespace Round

open Classical in
/-- Event that `a x` covers all test trips from `i` in `area` along direction `d` with budget
`flat R`. -/
def Cover (q : w.Round) (area : Set ℕ) (d : Bool) (R : ℕ) (a : Ω → Finset I) (i : I) (x : Ω) :=
  (q.test area d (flat R) i).Covers (a x)

open Classical in
/-- From any `i` in `area`, either the empty path is a `flat 1` test trip or there is a
`flat 2` trip of at most two vertices to a `d`-shore vertex in `area` satisfying `P`. -/
private theorem Links.start (link : q.Links d P) (dir : Bool) (hi : w.place i ∈ area) :
    [] ∈ q.test area dir (flat 1) i ∨ ∃ y l, P y ∧ w.Shore d y ∧ w.place y ∈ area ∧
      q.Trip area i y (flat 2) l ∧ l.toFinset.card ≤ 2 := by
  obtain ⟨l, hl, hh⟩ := q.spine hi dir
  cases l with
  | nil => exact .inl hl
  | cons g rest =>
    right
    have ho := hh g (by simp)
    obtain ⟨j, _, ht⟩ := hl
    change q.Trip area i j (flat 1) ([] ++ g :: rest) at ht
    by_cases he : dir = d
    · subst dir
      obtain ⟨u, _, _, hm, he⟩ := ho
      have hg : P g := he ▸ link.east _ hm
      have ho := hh g (by simp)
      exact ⟨g, [g], hg, ho.info.1, ho.info.2.1, ht.redirect.more (fun _ => by norm_num [flat]), by
        simp⟩
    · have he' : dir = !d := by cases dir <;> cases d <;> simp_all
      obtain ⟨y, l, hy, hs, hp, ht, hl⟩ := link.divert ht (he' ▸ ho.info.1)
      refine ⟨y, l, hy, hs, hp.symm ▸ ho.info.2.1, ht, ?_⟩
      have sub : l.toFinset ⊆ {g, y} := by
        intro k hk
        simpa using hl (List.mem_toFinset.mp hk)
      exact (Finset.card_le_card sub).trans ((Finset.card_insert_le ..).trans (by simp))

open Classical in
/-- Reduces the `dir`-covering probability at budget `2 + R` from any `i` in `area` to
`2 * pins.rate + B`, given a bound `B` on `d`-shore vertices satisfying `P`. -/
theorem Links.reduce (link : q.Links d P) (dir : Bool) (hi : w.place i ∈ area)
    (pin : ∀ x, a x ⊆ pins.success x) {R : ℕ} {B : ℝ} (hn : 0 ≤ B)
    (bound : ∀ y, P y → w.Shore d y → w.place y ∈ area → p.prob (q.Cover area dir R a y) ≤ B) :
    p.prob (q.Cover area dir (2 + R) a i) ≤ 2 * pins.rate + B := by
  rcases link.start dir hi with he | ⟨y, l, hy, hs, hp, ht, hk⟩
  · have hh : ∀ x, ¬q.Cover area dir (2 + R) a i x := by
      intro x hc
      have h :=
        test_mono _ _ _ _ (show flat 1 ≤ flat (2 + R) from fun _ => by
          simp only [flat]; omega) _ hc _ he
      simp [Trial.Hit] at h
    simp only [Law.prob, hh, ↓reduceIte, Finset.sum_const_zero]
    linarith [pins.pos]
  have hhit : p.prob (fun x => Trial.Hit (a x) l) ≤ 2 * pins.rate := by
    have hb := pins.extra_hit ∅ l.toFinset (Finset.disjoint_empty_right _)
    simp only [Finset.empty_subset, true_and, Pins.weight, Finset.card_empty, pow_zero,
      mul_one] at hb
    exact ((p.mono fun x ⟨g, hg, hm⟩ => ⟨g, List.mem_toFinset.mpr hg, pin x hm⟩).trans hb).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) pins.pos.le)
  apply le_trans _ ((p.either _ _).trans (add_le_add hhit (bound y hy hs hp)))
  apply p.mono
  intro x hc
  by_cases h : Trial.Hit (a x) l
  · exact .inl h
  · exact .inr (ht.carry h hc le_rfl)

open Classical in
/-- Escape lemma: if a finer round `q` covers `u ⊆ s` at budget `flat (F + R)` in direction `d`,
while `r` misses `s` but covers `t` in direction `!d` at budget `b ≤ flat F`, then `q` covers `u`
from some `g ∈ t` at budget `flat R`. -/
theorem Finer.escape (hr : q.Finer r) {R F : ℕ} {b : Budget} (hb : b ≤ flat F)
    {s t u : Finset I} (hsub : u ⊆ s) (hc : (q.test area d (flat (F + R)) i).Covers u)
    (hmiss : ¬(r.test area (!d) b i).Covers s) (ht : (r.test area (!d) b i).Covers t) :
    ∃ g ∈ t, (q.test area d (flat R) g).Covers u := by
  obtain ⟨l, hl, hn⟩ := Trial.missed hmiss
  obtain ⟨pre, g, rest, rfl, _, hg⟩ := (ht _ hl).first
  obtain ⟨_, _, hpath⟩ := hl
  obtain ⟨l, hl, h⟩ := hr.trip (hpath.redirect.more hb)
  refine ⟨g, hg, hl.carry ?_ hc le_rfl⟩
  rintro ⟨j, hj, hm⟩
  have hh := h hj
  exact hn ⟨j, by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at *; tauto, hsub hm⟩

end Round

namespace Ledger

variable [Fintype I] {gamma alpha : ℝ} {gate : Trial.Gates pins w.place K gamma alpha}
  {old : w.Round} {D : Depths K} {M A : ℝ}
  {fresh : Pins p I} (draw : gate.Draw fresh)

open Classical in
/-- Hypotheses for switching covering probability bounds from direction `!d` to `d` across
refining rounds `old → r → q`. -/
structure Switched (gate : Trial.Gates pins w.place K gamma alpha) (old : w.Round) (area : Set ℕ)
    (d : Bool) (D : Depths K) (M A : ℝ) (draw : gate.Draw fresh)
    (r q : w.Round) (P : I → Prop) (a : Ω → Finset I) (b err v U : ℝ) : Prop where
  /-- Ledger controlling opposite-direction `(!d)` tests in round `old`. -/
  ledger : Ledger gate old area d D M A
  /-- Intermediate round `r` refines `old`. -/
  mid : r.Finer old
  /-- Target round `q` refines `r`. -/
  last : q.Finer r
  /-- Round `q` links vertices along direction `d` to the predicate `P`. -/
  link : q.Links d P
  /-- Selected key set `a x` is contained in the thinned draw `draw.thin x`. -/
  thinned : ∀ x, a x ⊆ draw.thin x
  /-- Uniform upper bound `U` on old `(!d)`-covering probabilities of `draw.available`. -/
  crude : ∀ i, w.place i ∈ area → p.prob (old.Cover area (!d) D.step draw.available i) ≤ U
  /-- Upper bound `err` on the straddler mass at every `d`-shore vertex in `area`. -/
  rare : ∀ i, w.place i ∈ area → w.Shore d i →
    pins.mass ((book gate area d D r i (flat D.limit)).filter
      (fun s => r.Straddles d s area i)) ≤ err
  /-- Lower bound `b` on the `band` pin mass at every `P`-vertex in `area`. -/
  large : ∀ i, w.place i ∈ area → P i → b ≤ pins.mass (band gate area d D r i)
  /-- Positivity of the lower band-mass threshold `b`. -/
  positive : 0 < b
  /-- Straddler and discard errors total at most `b / 4`. -/
  small : err + loss K M A ≤ b / 4
  /-- Pair-collision parameter `12 * beta` is strictly smaller than `b ^ 2`. -/
  pairs : 12 * beta pins K M A < b ^ 2
  /-- Nonnegativity of the shared barrier-event probability bound `v`. -/
  nonneg : 0 ≤ v
  /-- Any heavy cut family `B` induces an event of probability at most `v` triggered by `P`-keys
whose `band` contains `B` and independent of lower-rank `d`-covers. -/
  shared : ∀ B, b / 4 ≤ pins.mass B → ∃ event : Ω → Prop, p.prob event ≤ v ∧
    (∀ g, w.place g ∈ area → P g → B ⊆ band gate area d D r g → ∀ x, g ∈ a x → event x) ∧
    ∀ j, (∀ s ∈ B, s.Nonempty ∧ ∀ g ∈ s, w.rank j < w.rank g) →
      ∀ R, p.Independent event (q.Cover area d R a j)

namespace Switched

variable {draw} {b err v U : ℝ} (h : Switched gate old area d D M A draw r q P a b err v U)

open Classical in
include h in
/-- One-step contraction at a `d`-shore `P`-vertex `i`, bounding the budget-`D.max + R` cover
probability in terms of a uniform budget-`R` bound `S`. -/
private theorem at_key (hi : w.place i ∈ area) (he : w.Shore d i) (hp : P i)
    {R : ℕ} {S : ℝ} (hS : 0 ≤ S) (bound : ∀ j, w.place j ∈ area →
      p.prob (q.Cover area d R a j) ≤ S) :
    p.prob (q.Cover area d (D.max + R) a i) ≤ error K D M A U fresh.rate + err +
      K * pins.rate * M + K * v * S := by
  have rare := h.rare i hi he
  obtain ⟨t, ht, B, hB, hall, hrank⟩ :=
    h.ledger.barriers h.mid hi rare (h.large i hi hp) h.positive h.small h.pairs
  obtain ⟨e, he, pass, indep⟩ := h.shared B hB
  have hc := cut hi base (band_sub ht)
  have inside : ∀ j ∈ t, w.place j ∈ area := fun _ hj =>
    Round.keys_inside ((core area d D r hi base).refines _ hc.1) hc.2 hj
  have each : ∀ j ∈ t, p.prob (fun x => e x ∧ q.Cover area d R a j x) ≤ v * S := by
    intro j hj
    rw [indep j (fun s hs => ⟨(hrank _ hs).1, fun g hg => (hrank _ hs).2 g hg j hj⟩) R]
    exact mul_le_mul he (bound _ (inside _ hj)) (p.positive _) h.nonneg
  have high : p.prob (fun x => ∃ j ∈ t, e x ∧ q.Cover area d R a j x) ≤ K * v * S := by
    apply ((p.union_finset t _).trans (Finset.sum_le_sum each)).trans
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem.mp ht).1) (mul_nonneg h.nonneg hS)
  have low := h.ledger.joint_hit draw h.mid hi rare (h.crude _ hi)
  apply le_trans _ ((p.either _ _).trans (add_le_add low high))
  apply p.mono
  intro x hx
  have hD := D.order
  obtain ⟨g, hg, ho⟩ :=
    Round.hits hi (show flat 1 ≤ flat (D.max + R) from fun _ => by simp only [flat]; omega) hx
  by_cases hwest : (r.test area (!d) (depth w d D i) i).Covers (draw.thin x)
  · exact .inl ⟨hwest, g, h.thinned x hg, h.last.on ho⟩
  have hd : depth w d D i ≤ flat D.max := (range_depth w d D _).2.trans (fun _ => hD.2.2.2.2)
  obtain ⟨j, hj, hcov⟩ := h.last.escape hd (h.thinned x) hx hwest (mem.mp ht).2.1
  have pg : P g := by obtain ⟨u, _, _, hm, rfl⟩ := ho; exact h.link.east u hm
  exact .inr ⟨j, hj, pass g ho.info.2.1 pg (hall g ho.info.2.1 ho.info.2.2.1) x hg, hcov⟩

open Classical in
include h in
/-- Iterates the direction-switched contraction `j` times to bound the `d`-covering probability
at budget `j * (2 + D.max)` by `t / 2 + (K * v) ^ j`. -/
theorem iterate {t : ℝ} (ht : 0 ≤ t) (herr : 0 ≤ err) (hU : 0 ≤ U)
    (he : 2 * pins.rate + error K D M A U fresh.rate + err + K * pins.rate * M ≤ t / 4)
    (hv : K * v ≤ 1 / 2) (j : ℕ) (hi : w.place i ∈ area) :
    p.prob (q.Cover area d (j * (2 + D.max)) a i) ≤ t / 2 + (K * v) ^ j := by
  have vpos := h.nonneg
  induction j generalizing i with
  | zero =>
    rw [pow_zero]
    linarith [p.positive (fun x => ¬q.Cover area d (0 * (2 + D.max)) a i x),
      p.neg (q.Cover area d (0 * (2 + D.max)) a i)]
  | succ j ih =>
    let S := t / 2 + (K * v) ^ j
    have hS : 0 ≤ S := by unfold S; positivity
    have hpos : 0 ≤ error K D M A U fresh.rate + err + K * pins.rate * M + K * v * S := by
      have := fresh.pos
      have := pins.pos
      have := h.ledger.positive.1
      have := h.ledger.mass
      unfold error
      positivity
    have hb := h.link.reduce d hi (fun x => (h.thinned x).trans (draw.pinned x)) hpos
      (fun _ hp he hi => h.at_key hi he hp hS (fun _ hi => ih hi))
    rw [Nat.succ_mul, add_comm (j * _ ), add_assoc, pow_succ']
    apply hb.trans
    unfold S
    linarith only [he, mul_le_mul_of_nonneg_right hv ht]

end Switched
end Ledger
end Cslib.Polyhedra.Hirsch.Layer.Board
