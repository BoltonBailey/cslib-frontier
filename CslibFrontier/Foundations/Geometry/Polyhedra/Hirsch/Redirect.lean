/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Board
import CslibFrontier.Tactic.FinsetCard

/-!
# Trip redirection, site-key bounds, and round refinement

Proves decomposition and redirection lemmas for `Board.Round.Trip`: splitting a trip at any charged
key (`Trip.split`), truncating and redirecting it to terminate at that key (`Trip.redirect`),
carrying test covers across missed trip prefixes (`Trip.carry`, `transfers`), and bounding charged
keys per site by the middle-layer budget (`Trip.bound`). Packages budgeted board tests into
`Trial.Tests` (`Round.tests`) and introduces round refinement (`Round.Finer`) in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.tests`: packages short/long/continuation board tests
  into a `Trial.Tests` structure with bounded keys per site.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Finer`: refinement order between rounds (`q` has a
  subset of `r`'s marks and a superset of `r`'s jumps).

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.split`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.step`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.redirect`: splitting a trip at a charged key,
  single-step trips, and redirecting a trip to end at any charged key.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.carry`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.transfers`: transferring `r.test` covers along missed
  trip prefixes.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Trip.bound`: the number of charged keys at site `x` on
  a trip is at most `b (3 * x + 1)`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Finer.refl`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Finer.trip`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Finer.test`: reflexivity of `Finer`, sublist trip
  lifting, and refinement of board tests across finer rounds.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Redirect` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board.Round

variable {I : Type*} {n : ℕ} {w : Board I n}
  {r q : w.Round} {area : Set ℕ} {i j k g : I} {a b c : Budget} {path pre rest : List I}

open Classical in
/-- Splits a trip whose charged list is `pre ++ g :: rest` at the marked vertex `u` in `area`
that emitted `g = w.step u d`, accounting for the prefix budget plus `atLayer (w.layer u)`. -/
theorem Trip.split (h : r.Trip area i j b path) (he : path = pre ++ g :: rest) :
    ∃ u d a, r.Trip area i u a pre ∧ w.place u ∈ area ∧ r.mark u d ∧
      w.step u d = g ∧ a + atLayer (w.layer u) ≤ b := by
  induction h generalizing pre with
  | nil => simp at he
  | @go i j k d b a path hi hm ha ht ih =>
    have more : ∀ l, path = l ++ g :: rest → pre = r.charge i d ++ l →
        ∃ u e f, r.Trip area i u f pre ∧ w.place u ∈ area ∧ r.mark u e ∧
          w.step u e = g ∧ f + atLayer (w.layer u) ≤ b := by
      intro l he' he''
      obtain ⟨u, e, f, hf, hu, hg, hkey, hb⟩ := ih he'
      rw [he'']
      exact ⟨u, e, _,.go hi hm le_rfl hf, hu, hg, hkey, by
        rw [add_assoc]
        exact (add_le_add_right hb _).trans ha⟩
    by_cases hc : r.mark i d
    swap
    · exact more pre (by simpa [charge, hc] using he) (by simp [charge, hc])
    cases pre with
    | nil =>
      have hg : w.step i d = g := (List.cons.inj (by simpa only [charge, ite_eq_left hc,
        List.singleton_append, List.nil_append] using he)).1
      exact ⟨i, d, 0,.nil, hi, hc, hg, by simpa using (le_self_add.trans ha)⟩
    | cons x l =>
      simp only [charge, ite_eq_left hc, List.cons_append, List.nil_append, List.cons.injEq] at he
      exact more l he.2 (by simp [charge, hc, he.1])

open Classical in
/-- A single valid move from `i` inside `area` forms a trip with budget `atLayer (w.layer i)`. -/
theorem Trip.step (hi : w.place i ∈ area) {d : Bool} (hm : r.Move i d j) :
    r.Trip area i j (atLayer (w.layer i)) (r.charge i d) := by
  simpa using Trip.go hi hm (le_refl (atLayer (w.layer i) + 0)) (.nil (b := 0))

open Classical in
/-- Any trip emitting `pre ++ g :: rest` can be redirected to end at `g` with charged list
`pre ++ [g]` within the same budget. -/
theorem Trip.redirect (h : r.Trip area i j b (pre ++ g :: rest)) :
    r.Trip area i g b (pre ++ [g]) := by
  obtain ⟨u, d, a, hp, hu, hc, rfl, hb⟩ := h.split rfl
  simpa [charge, hc] using (hp.append (.step hu (r.basic (r.middle _ _ hc).2 d))).more hb

open Classical in
/-- If a trip from `i` to `j` with budget `a` avoids `s` and `s` covers `r.test area d c i` with
`a + b ≤ c`, then `s` also covers `r.test area d b j`. -/
theorem Trip.carry {d : Bool} {s : Finset I} (h : r.Trip area i j a path)
    (hn : ¬Trial.Hit s path) (hc : (r.test area d c i).Covers s) (hb : a + b ≤ c) :
    (r.test area d b j).Covers s := by
  rintro l ⟨v, hv, ht⟩
  obtain ⟨g, hg, hs⟩ := hc _ ⟨v, hv, (h.append ht).more hb⟩
  exact ⟨g, (List.mem_append.mp hg).resolve_left (fun hh => hn ⟨g, hh, hs⟩), hs⟩

open Classical in
/-- Whenever `a + b ≤ c`, `r.paths area a i` transfers covers of `r.test area d c i` to
`r.test area d b`. -/
theorem transfers (d : Bool) (hb : a + b ≤ c) :
    (r.paths area a i).Transfers (r.test area d c i) (r.test area d b) := by
  rintro pre g rest ⟨j, hp⟩ s hc hn hg
  apply hp.redirect.carry _ hc hb
  rintro ⟨v, hv, hs⟩
  rcases List.mem_append.mp hv with hh | hh
  · exact hn ⟨v, hh, hs⟩
  · exact hg (List.mem_singleton.mp hh ▸ hs)

open Classical in
/-- The number of distinct charged keys at site `x` along a trip with budget `b` is at most the
middle-layer budget `b (3 * x + 1)`. -/
theorem Trip.bound (h : r.Trip area i j b path) (x : ℕ) :
    (Trial.keysAt w.place path {x}).card ≤ b (3 * x + 1) := by
  induction h with
  | nil => simp [Trial.keysAt]
  | @go i j k d b a path hi hm ha ht ih =>
    have hh := ha (3 * x + 1)
    simp only [Pi.add_apply] at hh
    by_cases hc : r.mark i d
    swap
    · simpa [charge, hc] using ih.trans (Nat.le_add_left .. |>.trans hh)
    have mid := (r.middle _ _ hc).1
    have eq := (w.middle_step mid hm.1 d).2
    by_cases hx : w.place i = x
    · have he : 3 * x + 1 = w.layer i := by unfold Middle at mid; unfold place at hx; omega
      simp only [atLayer, ite_eq_left he] at hh
      have sub : Trial.keysAt w.place (r.charge i d ++ path) {x} ⊆
          insert (w.step i d) (Trial.keysAt w.place path {x}) := by
        intro v hv
        simp [charge, hc] at hv ⊢
        tauto
      finset_card
    · have he : Trial.keysAt w.place (r.charge i d ++ path) {x} =
          Trial.keysAt w.place path {x} := by
        ext v
        simp [charge, hc]
        grind
      rw [he]
      omega

open Classical in
/-- Packages the short test (budget `a ≤ flat e`), long test (budget `b ≥ a + flat d`), and
continuation test (budget `flat d`) of `r` into a `Trial.Tests w.place e d`. -/
def tests (r : w.Round) (area : Set ℕ) (dir : Bool) (i : I) (a b : Budget) (e d : ℕ)
    (he : a ≤ flat e) (hb : a + flat d ≤ b) : Trial.Tests w.place e d where
  short := r.test area dir a i
  long := r.test area dir b i
  next := r.test area dir (flat d)
  refines := test_mono _ _ _ _ (le_self_add.trans hb)
  transfer := fun pre g rest ⟨j, _, ht⟩ => transfers dir hb pre g rest ⟨j, ht⟩
  shortBound := fun _ ⟨_, _, ht⟩ x => (ht.bound x).trans (he _)
  nextBound := fun _ _ ⟨_, _, ht⟩ x => ht.bound x

open Classical in
/-- Round `q` is finer than `r` if `q` marks a subset of `r`'s transitions and allows all of `r`'s
jumps. -/
structure Finer (q r : w.Round) : Prop where
  /-- Every transition marked in `q` is also marked in `r`. -/
  marks : ∀ i d, q.mark i d → r.mark i d
  /-- Every jump available in `r` is also available in `q`. -/
  jumps : ∀ i d j, r.jump i d j → q.jump i d j

open Classical in
/-- Every round is finer than itself. -/
theorem Finer.refl (r : w.Round) : r.Finer r := ⟨fun _ _ h => h, fun _ _ _ h => h⟩

open Classical in
/-- Every `r`-trip lifts to a `q`-trip with the same endpoints and budget whose charged key list
is a subset of the original list. -/
theorem Finer.trip (h : q.Finer r) (ht : r.Trip area i j b path) :
    ∃ l, q.Trip area i j b l ∧ l ⊆ path := by
  induction ht with
  | nil => exact ⟨[],.nil, fun _ hh => hh⟩
  | go hi hm ha ht ih =>
    obtain ⟨l, hl, hs⟩ := ih
    refine ⟨_,.go hi ⟨hm.1, hm.2.imp_right (h.jumps _ _ _)⟩ ha hl, ?_⟩
    intro v hv
    rcases List.mem_append.mp hv with hh | hh
    · obtain ⟨hc, he⟩ := q.charge_mem.mp hh
      exact List.mem_append_left _ (r.charge_mem.mpr ⟨h.marks _ _ hc, he⟩)
    · exact List.mem_append_right _ (hs hh)

open Classical in
/-- If `q.Finer r` and `a ≤ b`, then `r.test area d a i` refines `q.test area d b i`. -/
theorem Finer.test (h : q.Finer r) {d : Bool} (hb : a ≤ b) :
    (r.test area d a i).Refines (q.test area d b i) := by
  rintro s hc path ⟨j, hj, ht⟩
  obtain ⟨l, hl, hs⟩ := h.trip ht
  obtain ⟨g, hg, hm⟩ := hc _ ⟨j, hj, hl.more hb⟩
  exact ⟨g, hs hg, hm⟩

end Cslib.Polyhedra.Hirsch.Layer.Board.Round
