/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Legs

/-!
# From compressed-board decorations to `PrimaryLemma`

Closes the layer construction of [OpenAI2026Hirsch] by building a `World.Potential` on any
`World X n` from a safe, fixed, promised decoration `A` on its compressed leg-board `w.legs`:
`Decoration.dense` gives the `chance⁻¹` occurrence density on non-blank states, while expanding
`Decoration.escape` trips via `World.Leg.expand` and `World.expand_dest` produces bounded-turn
escape walks from every `width`-blank state. Choosing valid dials via `Dials.choose` discharges
`Layer.PrimaryLemma` (`Layer.primary`).

## Main results

* `Layer.primary`: unconditional proof of `Cslib.Polyhedra.Hirsch.Layer.PrimaryLemma`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Potential` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer.World

open Board Naming

variable {X : Type*} {n : ℕ} {u : Dials} {v : u.Valid} {w : World X n} {width : ℕ} {hw : 3 ≤ width}
  (A : (w.legs width v hw).Decoration) (z : Sample u)

/-- Pullback of `A.Occurs v z` to an original world state `x : X` via `.inl x`. -/
private def occurs (x : X) := A.Occurs v z (.inl x)

/-- Occurrence `occurs A z x` never holds at a `width`-blank state `x`. -/
private theorem blank_free (x : X) (hb : w.Blank width x) : ¬occurs A z x :=
  fun hh => (w.mid_real width (u.a ^ u.h) hw (pow_pos (by have := v.base; omega) _) x).mp hh.1 hb

/-- If every vertex charged by `(A.round v z).charge (.inl x) d` lies at board place `s`, then
`x` is `Permitted` at sub-block index `s` in direction `d`. -/
private theorem permits {x : X} {d : Bool} {s : ℕ}
    (hh : ∀ g ∈ (A.round v z).charge (.inl x) d, (w.legs width v hw).w.place g = s) :
    w.Permitted width (u.a ^ u.h) (occurs A z) s d x := fun y hy ho =>
  have hm : (A.round v z).mark (.inl x) d := ⟨.inl y, hy, ho⟩
  have key := hh _ ((A.round v z).charge_mem.mpr ⟨hm, rfl⟩)
  have eq := ((w.legs width v hw).w.middle_step ((A.round v z).middle _ _ hm).1
    ((A.round v z).middle _ _ hm).2 d).2
  have he := w.at_real width (u.a ^ u.h) hw (pow_pos (by have := v.base; omega) _) x
  (congrArg (· % (u.a ^ u.h)) hy.info.2.2.1).trans (he.symm.trans (eq.symm.trans key))

/-- Expands a trip in `A.round v z` ending at a dead compressed vertex whose charged vertices
all share place `s` into a `World.Resume` walk with turn budget `Network.total u b`. -/
private theorem expand {i j : Compressed X} {b : Budget} {path : List (Compressed X)} {par s : ℕ}
    (ht : (A.round v z).Trip Set.univ i j b path) (hd : ¬(w.legs width v hw).w.live j)
    (hh : ∀ g ∈ path, (w.legs width v hw).w.place g = s) :
    ∀ e, w.Resume width (u.a ^ u.h) (occurs A z) par s e (Board.Network.total u b) i := by
  classical
  induction ht with
  | @nil i b =>
    intro e
    rcases i with x | _
    · exact fun hp =>
        .done ⟨hp, fun h => (blank_free A z _ (by_contra fun h => hd (.inl h)) h).elim⟩
          (if hl : w.live x then .inr (by_contra fun hn => hd (.inr ⟨hl, hn⟩)) else .inl hl)
    · trivial
  | @go i j k d b a path _ hm ha _ ih =>
    intro e
    rcases i with x | _
    · have cost := Board.Network.total_spend (u := u) ((w.legs width v hw).w.bound _) ha
      have tail := ih hd (fun _ h => hh _ (List.mem_append_right _ h)) d
      have ok := permits A z (fun _ h => hh _ (List.mem_append_left _ h))
      have walk : w.Resume width (u.a ^ u.h) (occurs A z) par s d (Board.Network.total u a)
          (.inl x) :=
        match j, hm.2, tail with
        | _, .inl rfl, tail => expand_dest (blank_free A z) hm.1 ok tail
        | .inl _, .inr hj, tail => Leg.expand hj.1 ok tail
        | .inr _, .inr hj, _ => hj.1.elim
      exact fun hp => ((walk hp).redirect e).more cost
    · trivial

/-- Turn-count bound `Network.size u * (1 + (u.D u.h).step)` for expanded escape walks. -/
private def turns (u : Dials) := Board.Network.size u * (1 + (u.D u.h).step)

open Classical in
/-- Constructs a `World.Potential` over `Naming.law u v` on `w` with density parameter `chance`,
turn budget `turns u`, width `width ≥ 3`, and base `u.a ^ u.h`. -/
private theorem potential (v : u.Valid) (w : World X n) (width : ℕ) (hw : 3 ≤ width) {chance : ℕ}
    (hch : 0 < chance) (hsize : 2 * (u.count : ℝ) ≤ chance * u.gamma * (u.rate u.h) ^ 2) :
    Nonempty (w.Potential (law u v) chance (turns u) width (u.a ^ u.h)) := by
  let base := u.a ^ u.h
  have hb : 0 < base := pow_pos (by have := v.base; omega) _
  obtain ⟨A, safe, fixed, prom⟩ := Board.Legs.Decoration.exists_decoration (w.legs width v hw) v
  refine ⟨⟨fun x => {z | occurs A z x}, fun x hx => Board.Legs.Decoration.dense safe fixed v
    ((w.mid_real width base hw hb x).mpr hx) (.inl hx) hch hsize, fun x hx z => ?_⟩⟩
  obtain ⟨d, hd⟩ := w.shore_real width base hw hb hx
  obtain ⟨s, hs, j, l, hrest⟩ := Board.Legs.Decoration.escape prom z hd
  obtain ⟨hdead, ht, hh⟩ := hrest
  let par := w.block (width * base) x
  have one : ∀ y, w.block (width * base) y = par →
      w.index width base y + base * par = w.block width y :=
    fun y he => he ▸ w.parent width base y ▸ Nat.mod_add_div _ _
  have he := w.at_real width base hw hb x
  exact ⟨s + base * par,
    fun h => hs ((Nat.add_right_cancel (h.trans (one x rfl).symm)).trans he.symm),
    ((expand A z (par := par) ht hdead hh false rfl).more
      (Board.Network.total_le u le_rfl)).mono (fun y ⟨hy, ho⟩ =>
        ⟨hy, fun hh => (one y hy).symm.trans (congrArg (· + base * par) (ho hh))⟩) fun _ h => h⟩

end Cslib.Polyhedra.Hirsch.Layer.World

namespace Cslib.Polyhedra.Hirsch.Layer

/-- Proves `PrimaryLemma` by instantiating valid dials via `Dials.choose` and applying the
compressed-board potential construction. -/
theorem primary : PrimaryLemma := fun m hm => by
  classical
  obtain ⟨u, b, bits, chance, h1⟩ := Dials.choose m hm
  obtain ⟨v, hb, hi, hc, h2⟩ := h1
  obtain ⟨he, hkey, hs, hsize⟩ := h2
  refine ⟨b, bits, chance, World.turns u, hb, hi, hc, hkey, hs, Board.Naming.Sample u,
    inferInstance, Board.Naming.law u v, ?_⟩
  rw [he]
  exact fun _ _ w width hw => w.potential v width hw hc hsize

end Cslib.Polyhedra.Hirsch.Layer
