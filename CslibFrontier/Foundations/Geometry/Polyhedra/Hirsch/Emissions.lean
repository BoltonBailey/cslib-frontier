/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.PathSlack

/-!
# Vertex emissions, separating bundle codes, and state sequences

Connects partial vertex emissions (`Cslib.Polyhedra.Hirsch.Layer.World.Emissions`) on a world of
`L * (k + 2)` layers with separating bundle codes (`Cslib.Polyhedra.Hirsch.Layer.Bundles.Separates`)
to construct a `StateSequence` (`Cslib.Polyhedra.Hirsch.Layer.Bundles.sequence`). Every vertex
maps to a site index in `Fin L` via `World.site`, and escape walks avoiding conflicting label
emissions witness micro-layer identification for the path-slack construction.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.World.site`: site index `w.layer x / (k + 2)` in `Fin L`.
* `Cslib.Polyhedra.Hirsch.Layer.World.Emissions`: partial `A`-valued vertex emissions that fire on
  all micro-layers and escape in `D` turns without re-emitting the same symbol at another site.
* `Cslib.Polyhedra.Hirsch.Layer.Bundles.Separates`: bundle-code separation property ensuring that
  labels recover their bundle index and distinct sites disagree on every contest chain.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Bundles.sequence`: combining a separating bundle code with a
  `D`-turn emission scheme on a full world yields a `StateSequence` with at most
  `(2 * (D + 1) + 1) ^ V` states per layer and contraction factor `1 / 4`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Emissions` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {X A : Type*} {L k V D : ℕ}

namespace World

variable (w : World X (L * (k + 2)))

/-- Site index `w.layer x / (k + 2)` of vertex `x` in a world of `L * (k + 2)` layers. -/
def site (x : X) : Fin L :=
  ⟨w.layer x / (k + 2), (Nat.div_lt_iff_lt_mul (by omega)).mpr (w.bound x)⟩

/-- Any vertex on micro-layer `micro s j` lies in site `s`. -/
private theorem site_micro {x : X} {s : Fin L} {j : Fin k} (hx : w.layer x = micro s j)
    : w.site x = s := by
  apply Fin.ext
  simp only [site, hx, micro, add_assoc]
  rw [mul_comm s.val, Nat.mul_add_div (by omega : 0 < k + 2), Nat.div_eq_of_lt (by omega), add_zero]

/-- Direction `d` moves away from site `t`: east (`true`) when `t < w.site x`, west (`false`) when
`w.site x < t`. -/
private def Away (t : Fin L) (d : Bool) (x : X) := if d then t < w.site x else w.site x < t

/-- If vertex `x` is strictly to one side of site `t`, then `t ≠ w.site x`. -/
private theorem away_ne {t d x} (ha : w.Away t d x) : t ≠ w.site x := by
  cases d
  · exact ne_of_gt ha
  · exact ne_of_lt ha

/-- Stepping from a live vertex in the away direction `d` preserves `Away t d`. -/
private theorem away_step {t d x} (ha : w.Away t d x) (hl : w.live x) : w.Away t d (w.step x d)
    := by
  cases d
  · have hh : w.site (w.step x false) ≤ w.site x :=
      Nat.div_le_div_right (by have := w.west x hl; omega)
    exact lt_of_le_of_lt hh ha
  · have hh : w.site x ≤ w.site (w.step x true) :=
      Nat.div_le_div_right (by have := w.east x hl; omega)
    exact lt_of_lt_of_le ha hh

/-- Partial `A`-valued vertex emissions on `w` that fire on every micro-layer and admit `D`-turn
escape walks avoiding re-emission of the same symbol at any other site. -/
structure Emissions (A : Type*) (D : ℕ) where
  /-- Partial emission symbol assigned to each vertex. -/
  emit : X → Option A
  /-- Every vertex on a micro-layer `micro s j` emits some symbol. -/
  micro : ∀ (s : Fin L) (j : Fin k) x, w.layer x = Layer.micro s j → ∃ i, emit x = some i
  /-- From any emitting vertex `x`, every direction admits a `D`-turn escape walk on which any
  vertex re-emitting the same symbol shares `w.site x`. -/
  escape : ∀ x i, emit x = some i → ∀ d,
    w.Escape (fun y => emit y = some i → w.site y = w.site x) x d D

end World

namespace Bundles

variable (code : Bundles L V)

/-- Separation property for a bundle code `code`: labels uniquely determine their bundle index, and
for any contest `e` and distinct site `s ≠ e.1`, some member label of `e` is unused at site `s` for
that contest's bundle index. -/
structure Separates : Prop where
  /-- Equal labels across arbitrary sites and arena elements come from the same bundle index. -/
  index : ∀ s t i j a b, code.label s i a = code.label t j b → i = j
  /-- Any contest `e` has a member label disjoint from all labels of `e`'s bundle index at any
  other site `s ≠ e.1`. -/
  separates : ∀ e : code.Contest, ∀ s, e.1 ≠ s →
    ∃ l, code.member e l ∧ ∀ a, code.label s (Contest.index code e) a ≠ l

/-- Vertex `x` avoids label `l` under emission `p` if its emitted symbol (if any) never maps to `l`
at site `w.site x`. -/
private def avoids {w : World X (L * (k + 2))} (p : w.Emissions code.idx D) (l : Fin V) (x : X) :=
  ∀ i, p.emit x = some i → ∀ a, code.label (w.site x) i a ≠ l

variable {code} {w : World X (L * (k + 2))} (sep : code.Separates) (p : w.Emissions code.idx D)

include sep in
/-- If `x` does not emit the bundle index of contest `e`, then `x` avoids every member label of
`e`. -/
private theorem avoids_other {e : code.Contest} {l : Fin V} (hl : code.member e l)
    {x : X} (hn : p.emit x ≠ some (Contest.index code e)) : code.avoids p l x := by
  obtain ⟨a, _, ha⟩ := hl
  intro j hj b hb
  have he := sep.index _ _ _ _ _ _ (hb.trans ha.symm)
  exact hn (he ▸ hj)

include sep in
/-- From any vertex moving away from contest `e`'s site `e.1`, there is a member label `l` of `e`
admitting a `D`-turn escape walk that everywhere avoids `l`. -/
private theorem avoids_escape (e : code.Contest) (d : Bool) :
    ∀ x, w.Away e.1 d x → ∃ l, code.member e l ∧ w.Escape (code.avoids p l) x d D := by
  apply w.induct
  intro x ih hx
  by_cases he : p.emit x = some e.2.1
  · obtain ⟨l, hl, ha⟩ := sep.separates e _ (w.away_ne hx)
    refine ⟨l, hl, (p.escape x _ he d).mono ?_ (fun _ h => h)⟩
    intro y hy
    by_cases hh : p.emit y = some e.2.1
    · intro j hj a
      rw [Option.some.inj (hj.symm.trans hh), hy hh]
      exact ha a
    · exact avoids_other sep p hl hh
  · by_cases hv : w.live x
    · obtain ⟨l, hl, hh⟩ := ih hv d (w.away_step hx hv)
      exact ⟨l, hl,.go (avoids_other sep p hl he) hv (by simp [World.turn]) hh⟩
    · obtain ⟨l, hl, _⟩ := sep.separates e _ (w.away_ne hx)
      exact ⟨l, hl,.done (avoids_other sep p hl he) hv⟩

include sep p in
/-- A separating bundle code `code` and `D`-turn emissions `p` on a full world produce a
`StateSequence` with at most `(2 * (D + 1) + 1) ^ V` states per layer and factor `1 / 4`. -/
theorem sequence (hw : w.Full) : Nonempty (StateSequence code ((2 * (D + 1) + 1) ^ V) k (1 / 4)) :=
    by
  apply World.sequence D (code.avoids p) w hw
  intro s j x hx
  obtain ⟨i, hi⟩ := p.micro s j x hx
  have he := w.site_micro hx
  refine ⟨⟨i, fun a => w.slack_zero D _ (fun hh => hh i hi a (by rw [he]))⟩, fun e hn => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, w.Away e.1 d x := by
    rw [← he] at hn
    rcases lt_or_gt_of_ne hn with hh | hh
    · exact ⟨true, hh⟩
    · exact ⟨false, hh⟩
  obtain ⟨l, hl, hh⟩ := avoids_escape sep p e d x hd
  exact ⟨l, hl, (w.slack_pos D _ hh).ne'⟩

end Bundles
end Cslib.Polyhedra.Hirsch.Layer
