/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Rays

/-!
# Cut endpoints, straddling cuts, board cores, and shore links

Defines the directed left endpoint `Board.left` of a key set, the straddling predicate
`Round.Straddles` and right endpoint `Round.right` relative to a vertex `i`, and the `Trial.Core`
instance `Round.core` induced by `(!d)`-directed board tests. Proves strict monotonicity of left
and right endpoints under `Core.Newer` (`Round.newer_left`, `Round.newer_right`) and introduces
shore-linking hypotheses (`Round.Links`) supporting trip diversion (`Round.Links.divert`) in
[OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Board.left`: smallest directed site index `w.num d g` among
  `(!d)`-shore keys `g ∈ s`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Straddles`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.right`: existence and smallest directed site index of a
  key in `s` lying on the `d`-ray from `i`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.core`: `Trial.Core w.rank` built from `(!d)`-directed
  board tests at budgets `H` and `f`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Links`: property `P` satisfied by `d`-steps of
  `d`-marked middle vertices and linked via optional same-layer jumps from `(!d)`-marked vertices.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.On.right_le`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Straddles.endpoint`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Straddles.greater`: attainment and strict lower bound
  for `Round.right`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.west`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.falls_test`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.keys_inside`: left-endpoint attainment for
  `(!d)`-covers, rank decrease of board tests, and containment of minimal cover keys in `area`.
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.newer_left`,
  `Cslib.Polyhedra.Hirsch.Layer.Board.Round.newer_right`: `Core.Newer s t` strictly increases
  `left` and strictly decreases `right` (when `t` straddles `i`).
* `Cslib.Polyhedra.Hirsch.Layer.Board.Round.Links.divert`: diverts a trip emitting a `(!d)`-shore
  key `g` into a trip ending at a `d`-shore key `y` at the same site satisfying `P y`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Endpoints` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section


namespace Cslib.Polyhedra.Hirsch.Layer.Board

variable {I : Type*} {n : ℕ} (w : Board I n) (d : Bool) (s : Finset I)

open Classical in
/-- Smallest directed site index `w.num d g` among all `(!d)`-shore keys `g ∈ s`. -/
def left := sInf {z | ∃ g ∈ s, w.Shore (!d) g ∧ w.num d g = z}

open Classical in
/-- Any `(!d)`-shore key `g ∈ s` gives an upper bound `w.left d s ≤ w.num d g`. -/
private theorem left_le {g : I} (hg : g ∈ s) (hh : w.Shore (!d) g) : w.left d s ≤ w.num d g :=
  Nat.sInf_le ⟨g, hg, hh, rfl⟩

namespace Round

variable {w} (r : w.Round) (area : Set ℕ) (i : I)

open Classical in
/-- Key set `s` straddles `i` in direction `d` if it contains some key on the `d`-ray from `i`
inside `area`. -/
def Straddles := ∃ g ∈ s, r.On area d i g

open Classical in
/-- Smallest directed site index `w.num d g` among keys `g ∈ s` lying on the `d`-ray from `i`
inside `area`. -/
def right := sInf {z | ∃ g ∈ s, r.On area d i g ∧ w.num d g = z}

variable {area d i s r} {t : Finset I} {H f : ℕ} {b : Budget}

open Classical in
/-- Any key `g ∈ s` on the `d`-ray from `i` satisfies `r.right d s area i ≤ w.num d g`. -/
theorem On.right_le {g : I} (ho : r.On area d i g) (hg : g ∈ s) :
    r.right d s area i ≤ w.num d g := Nat.sInf_le ⟨g, hg, ho, rfl⟩

open Classical in
/-- Every straddling set `s` attains `r.right d s area i` at some ray key `g ∈ s`. -/
theorem Straddles.endpoint (h : r.Straddles d s area i) :
    ∃ g ∈ s, r.On area d i g ∧ w.num d g = r.right d s area i := by
  obtain ⟨g, hg, ho⟩ := h
  exact Nat.sInf_mem (s := {z | ∃ g ∈ s, r.On area d i g ∧ w.num d g = z}) ⟨_, g, hg, ho, rfl⟩

open Classical in
/-- When `i` lies on the `d`-shore and `s` straddles `i`, `w.num d i < r.right d s area i`. -/
theorem Straddles.greater (h : r.Straddles d s area i) (hi : w.Shore d i) :
    w.num d i < r.right d s area i := by
  obtain ⟨_, _, ho, he⟩ := h.endpoint
  exact he ▸ ho.strict hi

open Classical in
/-- Any cover `s` of `r.test area (!d) b i` (`flat 1 ≤ b`) achieves its left endpoint
`w.left d s ≤ w.num d i` at some `(!d)`-shore key `g ∈ s`. -/
theorem west (hi : w.place i ∈ area) (hb : flat 1 ≤ b) (hc : (r.test area (!d) b i).Covers s) :
    w.left d s ≤ w.num d i ∧ ∃ g ∈ s, w.Shore (!d) g ∧ w.num d g = w.left d s := by
  obtain ⟨g, hg, ho⟩ := hits hi hb hc
  have hf := ho.info.2.2.1.forward
  have h₁ := w.reverse d i
  have h₂ := w.reverse d g
  have hh : w.num d g ≤ w.num d i := by unfold num at *; omega
  exact ⟨(w.left_le d s hg ho.info.1).trans hh,
    Nat.sInf_mem (s := {z | ∃ g ∈ s, w.Shore (!d) g ∧ w.num d g = z}) ⟨_, g, hg, ho.info.1, rfl⟩⟩

open Classical in
/-- Every charged key on a path in `r.test area d b g` has strictly smaller `w.rank` than `g`. -/
theorem falls_test (r : w.Round) (area : Set ℕ) (d : Bool) (b : Budget) :
    Trial.Falls w.rank (r.test area d b) := by
  rintro g path ⟨_, _, ht⟩ j hj
  exact (ht.member hj).2

open Classical in
/-- Every key in a minimal cover of `r.test area d b i` lies inside `area`. -/
theorem keys_inside (hc : (r.test area d b i).Covers s) (hm : (r.test area d b i).Minimal s)
    {g : I} (hg : g ∈ s) : w.place g ∈ area := by
  obtain ⟨l, t, ⟨_, _, ht⟩, _⟩ := hm.essential hc hg
  exact (ht.member (by simp : g ∈ l ++ g :: t)).1

open Classical in
/-- Constructs the `Trial.Core w.rank` at `i` from `(!d)`-directed board tests of short budget
`H` and long budget `f` (`1 ≤ H`, `2 * H ≤ f`). -/
def core (r : w.Round) (area : Set ℕ) (d : Bool) (H f : ℕ) (i : I)
    (hi : w.place i ∈ area) (hH : 1 ≤ H) (hf : 2 * H ≤ f) : Trial.Core w.rank where
  short := r.test area (!d) (flat H) i
  long := r.test area (!d) (flat f) i
  paths := r.paths area (flat H) i
  near := r.test area (!d) (flat H)
  far := r.test area (!d) (flat (f - H))
  inhabited := by
    obtain ⟨l, ⟨j, hj, ht⟩, _⟩ := r.spine hi (!d)
    exact ⟨l, j, hj, ht.more (fun _ => hH)⟩
  includes := fun _ ⟨j, _, ht⟩ => ⟨j, ht⟩
  refines := test_mono _ _ _ _ (fun _ => by simp only [flat]; omega)
  transfer := transfers _ (fun _ => by simp only [Pi.add_apply, flat]; omega)
  nested := fun _ => test_mono _ _ _ _ (fun _ => by simp only [flat]; omega)
  falls := r.falls_test area (!d) (flat H)

variable {hi : w.place i ∈ area} {hH : 1 ≤ H} {hf : 2 * H ≤ f}

open Classical in
/-- If `s` is a cut and `Newer s t` holds in `r.core`, then `w.left d t < w.left d s`. -/
theorem newer_left (hc : (r.core area d H f i hi hH hf).Cut s)
    (hn : (r.core area d H f i hi hH hf).Newer s t) : w.left d t < w.left d s := by
  have hh := (r.core area d H f i hi hH hf).refines _ hc.1
  obtain ⟨_, g, hg, hw, he⟩ := west hi (fun _ => hH) hh
  have inside := keys_inside hh hc.2 hg
  obtain ⟨j, hj, ho⟩ := hits inside (fun _ => show 1 ≤ f - H by omega) (hn.2.2 g hg).1
  have := ho.strict hw
  have := w.reverse d j
  have := w.reverse d g
  have := w.left_le d t hj ho.info.1
  omega

open Classical in
/-- If `Newer s t` holds in `r.core` and `t` straddles `i`, then
`r.right d s area i < r.right d t area i`. -/
theorem newer_right (hn : (r.core area d H f i hi hH hf).Newer s t)
    (ht : r.Straddles d t area i) : r.right d s area i < r.right d t area i := by
  obtain ⟨g, hg, ho, he⟩ := ht.endpoint
  obtain ⟨j, hj, hh, hle⟩ := ho.first hg (fun _ => hH) hn.2.1
  exact (hh.right_le hj).trans_lt (hle.trans_eq he)

open Classical in
/-- Linking condition on `r` for predicate `P`: `d`-marked transitions step into `P`, and every
`(!d)`-marked middle vertex reaches (either directly or via a `(!d)`-jump) a live middle vertex
whose `d`-step satisfies `P`. -/
structure Links (r : w.Round) (d : Bool) (P : I → Prop) : Prop where
  /-- Every `d`-marked transition lands on a vertex satisfying `P`. -/
  east : ∀ i, r.mark i d → P (w.step i d)
  /-- Every `(!d)`-marked vertex is linked (itself or by a `(!d)`-jump) to a live middle vertex
  whose `d`-step satisfies `P`. -/
  west : ∀ i, r.mark i (!d) →
    ∃ j, (j = i ∨ r.jump i (!d) j) ∧ w.Middle j ∧ w.live j ∧ P (w.step j d)

open Classical in
/-- Under `r.Links d P`, any trip emitting a `(!d)`-shore key `g` can be diverted at extra budget
`flat 1` to end at a `d`-shore key `y` at the same site with `P y` and charged keys in
`pre ++ [g, y]`. -/
theorem Links.divert {P : I → Prop} (h : r.Links d P) {g j : I} {pre rest : List I}
    (ht : r.Trip area i j b (pre ++ g :: rest)) (hw : w.Shore (!d) g) :
    ∃ y l, P y ∧ w.Shore d y ∧ w.place y = w.place g ∧
      r.Trip area i y (b + flat 1) l ∧ l ⊆ pre ++ [g, y] := by
  obtain ⟨u, e, a, hpre, hu, hm, he, hb⟩ := ht.split rfl
  have med := r.middle _ _ hm
  have info := w.middle_step med.1 med.2 e
  have eq := w.shore_inj (he ▸ info.1) hw
  subst e
  obtain ⟨v, hv, hmed, hl, hp⟩ := h.west u hm
  have heq : w.layer v = w.layer u :=
    hv.elim (fun e => by rw [e]) (fun h => (r.localJump _ _ _ h).2.1)
  have place : w.place v = w.place u := congrArg (· / 3) heq
  have pref : ∃ l, r.Trip area i v b l ∧ l ⊆ pre ++ [g] := by
    rcases hv with rfl | hj
    · exact ⟨pre, hpre.more (le_self_add.trans hb), fun _ hh => List.mem_append_left _ hh⟩
    · have hh := (hpre.append (.step hu ⟨med.2,.inr hj⟩)).more hb
      rw [charge, ite_eq_left hm, he] at hh
      exact ⟨_, hh, fun _ h => h⟩
  obtain ⟨l, ht', hs⟩ := pref
  have hy := w.middle_step hmed hl d
  have tail := Trip.step (place.symm ▸ hu) (r.basic hl d)
  refine ⟨_, _, hp, hy.1, hy.2.trans (place.trans (he ▸ info.2.symm)), ht'.append (tail.more ?_),
    ?_⟩
  · intro x
    simp only [atLayer, flat]
    split <;> omega
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · have := hs hx
      simp_all only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    · simp [(r.charge_mem.mp hx).2]

end Round
end Cslib.Polyhedra.Hirsch.Layer.Board
