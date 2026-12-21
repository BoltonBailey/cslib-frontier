/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.LiftTrip

/-!
# Block compression of a layered world into a board

Compresses blocks of width `width ≥ 3` inside a `World X n` into three-layer strips (offsets `0`,
`1`, `2` via `Compression.offset` and `Compression.code`), appending terminal sentinel states
`X × Bool` in `World.Compressed X := X ⊕ (X × Bool)`. By fast-forwarding non-blank interior runs
to their block boundary via `World.finish`, constructs the compressed transition `World.dest` and
packages the result as `World.board : Board (Compressed X) base`.

## Main definitions

* `Compression.offset`, `Compression.code`: three-state strip offset (`0` left blank, `1`
  interior, `2` right blank) and compressed layer coordinate modulo `base`.
* `World.Compressed`, `World.index`, `World.height`, `World.rankPlus`, `World.awake`: compressed
  state space, block index mod `base`, compressed layer height, shifted rank, and liveness.
* `World.finish`, `World.dest`, `World.board`: interior-run fast-forward, compressed single step,
  and resulting `Board (Compressed X) base`.

## Main results

* `World.height_real`, `World.offset_mid`, `World.offset_small`: layer decomposition on original
  states, characterization of non-blank interior states, and upper bound `< 3` on `offset`.
* `World.destination`: every step from an awake compressed state changes `height` by `±1`
  according to direction `d` and strictly decreases `rankPlus`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Compressed` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Layer

namespace Compression

open Classical in
/-- Position of layer `l` within its `width`-block: `0` at a left boundary (`width ∣ l`), `2` at
a right boundary (`width ∣ l + 1`), and `1` in the interior. -/
def offset (width l : ℕ) := if width ∣ l then 0 else if width ∣ l + 1 then 2 else 1

/-- Compressed board layer `3 * (l / width % base) + offset width l` assigned to raw layer `l`. -/
def code (width base l : ℕ) := 3 * (l / width%base) + offset width l

/-- Within the same `(width * base)`-block for `width ≥ 3`, consecutive layers `l` and `l + 1`
either both lie in the interior (`offset = 1`) or have consecutive compressed codes. -/
private theorem adjacent (width base l : ℕ) (hw : 3 ≤ width)
    (same : (l + 1) / width / base = l / width / base) :
    (offset width l = 1 ∧ offset width (l + 1) = 1) ∨
      code width base l + 1 = code width base (l + 1) := by
  have avoid {x y} (hp : 0 < y) (hs : y < width) (hx : width ∣ x) : ¬width ∣ x + y := fun he =>
    hs.not_ge (Nat.le_of_dvd hp (by simpa using Nat.dvd_sub he hx))
  by_cases hb : width ∣ l + 1
  · have hn : ¬width ∣ l := fun hh => avoid zero_lt_one (by omega) hh hb
    have h₁ := Nat.mod_add_div ((l + 1) / width) base
    have h₂ := Nat.mod_add_div (l / width) base
    rw [same] at h₁
    have h₃ := Nat.succ_div_of_dvd hb
    right
    simp only [code, offset, ite_eq_left hb, ite_eq_right hn]
    omega
  have h := Nat.succ_div_of_not_dvd hb
  by_cases ha : width ∣ l
  · exact .inr (by simp [code, offset, h, hb, ha, avoid (by omega : 0 < 2) (by omega) ha])
  by_cases hc : width ∣ l + 1 + 1
  · exact .inr (by simp [code, offset, h, hb, ha, hc])
  · exact .inl (by simp [offset, ha, hb, hc])

end Compression

namespace World

open Compression

variable {X : Type*} {n : ℕ} (w : World X n) (width base : ℕ)

/-- State space `X ⊕ (X × Bool)` of the compressed board, pairing original states with terminal
boundary sentinels. -/
abbrev Compressed (X : Type*) := X ⊕ (X × Bool)

/-- Index `w.block width x % base` of `x`'s `width`-block within its parent
`(width * base)`-block. -/
def index (x : X) := w.block width x % base

open Classical in
/-- Compressed board layer of a state in `Compressed X`. -/
def height : Compressed X → ℕ
  | .inl x => code width base (w.layer x)
  | .inr (x, d) => 3 * w.index width base x + if d then 2 else 0

/-- Rank on `Compressed X`, shifting original ranks up by `1` and assigning `0` to sentinels. -/
def rankPlus : Compressed X → ℕ
  | .inl x => w.rank x + 1
  | .inr _ => 0

/-- Liveness predicate on `Compressed X`: original states that are either non-blank at `width`
or live and non-blank at `width * base`. -/
def awake : Compressed X → Prop
  | .inl x => ¬w.Blank width x ∨ w.live x ∧ ¬w.Blank (width * base) x
  | .inr _ => False

open Classical in
/-- Walks from `x` in direction `d` until hitting a `width`-blank state (returning `.inl`) or a
dead state (returning the sentinel `.inr (x, d)`). -/
def finish (d : Bool) (x : X) : Compressed X :=
  if w.Blank width x then .inl x else if _h : w.live x then finish d (w.step x d) else .inr (x, d)
termination_by w.rank x
decreasing_by exact w.decrease _ _h _

open Classical in
/-- Single-step transition on `Compressed X`: one raw step from a `width`-blank state,
fast-forwarding via `finish` from an interior state, and fixing sentinels. -/
def dest (i : Compressed X) (d : Bool) : Compressed X :=
  match i with
  | .inl x => if w.Blank width x then .inl (w.step x d) else w.finish width d x
  | .inr _ => i

/-- Evaluates `height` on an original state `.inl x` as
`3 * w.index width base x + offset width (w.layer x)`. -/
theorem height_real (x : X) : w.height width base (.inl x) =
    3 * w.index width base x + offset width (w.layer x) := rfl

/-- A state `x` has interior offset `1` iff it is not `width`-blank. -/
theorem offset_mid (x : X) : offset width (w.layer x) = 1 ↔ ¬w.Blank width x := by
  unfold offset Blank
  split_ifs <;> simp_all

/-- The strip offset `offset width (w.layer x)` is strictly less than `3`. -/
theorem offset_small (x : X) : offset width (w.layer x) < 3 := by
  unfold offset
  split_ifs <;> omega

/-- A raw step staying in the same `(width * base)`-block with at least one `width`-blank
endpoint changes compressed `height` by `+1` (east) or `-1` (west). -/
private theorem adj {x : X} (hw : 3 ≤ width) (hl : w.live x) (d : Bool)
    (hs : w.block (width * base) (w.step x d) = w.block (width * base) x)
    (hb : w.Blank width x ∨ w.Blank width (w.step x d)) :
    if d then w.height width base (.inl (w.step x d)) = w.height width base (.inl x) + 1
    else w.height width base (.inl (w.step x d)) + 1 = w.height width base (.inl x) := by
  have hn : ¬(offset width (w.layer x) = 1 ∧ offset width (w.layer (w.step x d)) = 1) :=
    fun ⟨h₁, h₂⟩ => hb.elim ((w.offset_mid ..).mp h₁) ((w.offset_mid ..).mp h₂)
  simp only [block, ← Nat.div_div_eq_div_mul] at hs
  cases d
  · have he := w.west _ hl
    exact (he ▸ adjacent width base (w.layer (w.step x false)) hw (he ▸ hs.symm)).resolve_left
      fun h => hn h.symm
  · have he := w.east _ hl
    exact ((he.symm ▸ adjacent width base (w.layer x) hw (he.symm ▸ hs)).resolve_left hn).symm

open Classical in
/-- Fast-forwarding from a non-blank state `x` in direction `d` lands at shore height
`3 * w.index width base x + (if d then 2 else 0)` with strictly smaller `rankPlus`. -/
private theorem finished (hw : 3 ≤ width) (d : Bool) : ∀ x, ¬w.Blank width x →
    w.height width base (w.finish width d x) = 3 * w.index width base x + (if d then 2 else 0) ∧
      w.rankPlus (w.finish width d x) < w.rank x + 1 := by
  apply w.induct
  intro x ih hn
  rw [finish, ite_eq_right hn]
  by_cases hl : ¬w.live x
  · rw [dite_eq_right hl]
    exact ⟨rfl, Nat.zero_lt_succ _⟩
  push Not at hl
  rw [dite_eq_left hl]
  have hs := w.same_step hl hn d
  have hdec := w.decrease _ hl d
  by_cases hb : w.Blank width (w.step x d)
  · rw [finish, ite_eq_left hb]
    have h := w.adj width base hw hl d (by simp only [parent, hs]) (.inr hb)
    rw [w.height_real width base x, (w.offset_mid width x).mpr hn] at h
    exact ⟨by cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega,
      Nat.succ_lt_succ hdec⟩
  · obtain ⟨he, ht⟩ := ih hl d hb
    exact ⟨by rw [he, index, index, hs], ht.trans (Nat.succ_lt_succ hdec)⟩

open Classical in
/-- Taking a compressed step `w.dest width i d` from an awake state shifts `height` by `±1`
according to `d` and strictly decreases `rankPlus`. -/
theorem destination (hw : 3 ≤ width) (i : Compressed X) (hl : w.awake width base i) (d : Bool) :
    (if d then w.height width base (w.dest width i d) = w.height width base i + 1
      else w.height width base (w.dest width i d) + 1 = w.height width base i) ∧
    w.rankPlus (w.dest width i d) < w.rankPlus i := by
  rcases i with x | t
  · by_cases hb : w.Blank width x
    · obtain ⟨hl, hn⟩ := hl.resolve_left (not_not.mpr hb)
      rw [dest, ite_eq_left hb]
      exact ⟨w.adj width base hw hl d (w.same_step hl hn d) (.inl hb),
        Nat.succ_lt_succ (w.decrease _ hl d)⟩
    · rw [dest, ite_eq_right hb]
      obtain ⟨he, ht⟩ := w.finished width base hw d x hb
      refine ⟨?_, ht⟩
      rw [he, w.height_real, (w.offset_mid width x).mpr hb]
      cases d <;> simp
  · exact hl.elim

/-- The `Board (Compressed X) base` obtained by compressing `width`-blocks of `w` into
three-layer strips. -/
def board (hw : 3 ≤ width) (hb : 0 < base) : Board (Compressed X) base where
  layer := w.height width base
  live := w.awake width base
  rank := w.rankPlus
  step := w.dest width
  bound := by
    rintro (x | ⟨x, d⟩)
    · have := w.offset_small width x
      have : w.index width base x < base := Nat.mod_lt _ hb
      rw [height_real]
      omega
    · have : w.index width base x < base := Nat.mod_lt _ hb
      cases d <;> simp only [height, Bool.false_eq_true, ↓reduceIte] <;> omega
  west i hl := (w.destination width base hw i hl false).1
  east i hl := (w.destination width base hw i hl true).1
  decrease i hl d := (w.destination width base hw i hl d).2

end World
end Cslib.Polyhedra.Hirsch.Layer
