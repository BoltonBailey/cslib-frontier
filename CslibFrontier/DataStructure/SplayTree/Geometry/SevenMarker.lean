/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.ColumnPattern
public import Mathlib.Data.Fin.VecNotation

/-!
# Seven-column marker pattern and exact-key brackets

This module defines `sevenColumnPattern`, the seven-column two-row marker configuration
`![0, 0, 1, 1, 1, 0, 0]`, proves that both target-band and raw-band labelings yield the exact-key
inner bracket `A < B < F < E` and outer band containment under same-row ray disjointness, and
introduces the label-rule selectors (`MarkerLabelRule`, `localChildBand`, `markerPieceConstant`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.sevenColumnPattern`: seven-column, two-row marker pattern.
* `Cslib.DataStructure.SplayTree.Geometry.MarkerLabelRule`, `markerLabelKey`: target vs. raw
  (same-band or crossing) key-labeling rule.
* `Cslib.DataStructure.SplayTree.Geometry.localChildBand`: clipped monotone child-band index within
  a parent band `K`.
* `Cslib.DataStructure.SplayTree.Geometry.markerPieceConstant`: marker piece coefficient for an
  avoided permutation of size `s`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.seven_marker_bracket_of_labels`,
  `Cslib.DataStructure.SplayTree.Geometry.seven_marker_bracket_band_contains`: exact-key bracket
  and band containment for either target or raw labelings.
* `Cslib.DataStructure.SplayTree.Geometry.childBand_eq_of_localChildBand_eq`,
  `Cslib.DataStructure.SplayTree.Geometry.rawBand_ne_of_crossing`: child-band recovery and
  raw-band distinctness for crossing rays.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-- Seven-column, two-row marker configuration ordered left to right. -/
@[expose] def sevenColumnPattern : Fin 7 → Fin 2 := ![0, 0, 1, 1, 1, 0, 0]

/-- A uniform labeling rule for a seven-column occurrence yields the strict bracket
`A < B < F < E`. -/
theorem seven_marker_bracket_of_labels {n d : ℕ} (X : List (Fin n))
    (p : Fin 7 → Point n) {band : Fin n → Fin d} (hband : Monotone band)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = band (p i).1) ∨
      (∀ i, labels i = band (accessColAt X (p i))))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j)) :
    (p 0).1 < (p 2).1 ∧ (p 2).1 < (p 3).1 ∧ (p 3).1 < (p 5).1 ∧
      labels 0 ≤ band (p 0).1 ∧ band (p 5).1 ≤ labels 6 := by
  rcases hlabel with hlabel | hlabel
  · have hkeys : StrictMono (fun i => (p i).1) := fun i j hij =>
      hband.reflect_lt (by simpa only [← hlabel] using hlabels hij)
    exact ⟨hkeys (by decide), hkeys (by decide), hkeys (by decide), (hlabel 0).le,
      hlabel 5 ▸ (hlabels (by decide : (5 : Fin 7) < 6)).le⟩
  · have hraws : StrictMono (fun i => accessColAt X (p i)) := fun i j hij =>
      hband.reflect_lt (by simpa only [← hlabel] using hlabels hij)
    have hstep {i j : Fin 7} (hij : i < j) (hpat : sevenColumnPattern i = sevenColumnPattern j) :
        (p i).1 ≤ accessColAt X (p j) :=
      (hdisj i j hpat hij.ne).resolve_right (not_le_of_gt ((hraws hij).trans (hright j)))
    exact ⟨(hstep (by decide : (0 : Fin 7) < 1) rfl).trans_lt
        ((hraws (by decide)).trans (hright 2)),
      (hstep (by decide : (2 : Fin 7) < 3) rfl).trans_lt (hright 3),
      (hstep (by decide : (3 : Fin 7) < 4) rfl).trans_lt ((hraws (by decide)).trans (hright 5)),
      hlabel 0 ▸ hband (hright 0).le,
      hlabel 6 ▸ hband (hstep (by decide : (5 : Fin 7) < 6) rfl)⟩

/-- Every exact key in the outer bracket stays inside the seven label bands, for either labeling
rule. -/
theorem seven_marker_bracket_band_contains {n d : ℕ} (X : List (Fin n))
    (p : Fin 7 → Point n) {band : Fin n → Fin d} (hband : Monotone band)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = band (p i).1) ∨
      (∀ i, labels i = band (accessColAt X (p i))))
    (hright : ∀ i, accessColAt X (p i) < (p i).1)
    (hdisj : ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j)) {z : Fin n}
    (hz : keyBetween (p 0).1 (p 5).1 z) :
    labels 0 ≤ band z ∧ band z ≤ labels 6 := by
  obtain ⟨hAB, hBF, hFE, hlow, hhigh⟩ :=
    seven_marker_bracket_of_labels X p hband labels hlabels hlabel hright hdisj
  have hz' := (keyBetween_iff_of_le (hAB.trans (hBF.trans hFE)).le).mp hz
  exact ⟨hlow.trans (hband hz'.1), (hband hz'.2).trans hhigh⟩

/-- The raw-band rule separates rays that cross a child key boundary from rays wholly inside a
child key band. -/
inductive MarkerLabelRule where
  /-- Label by the target key. -/
  | target
  /-- Label by the raw key for rays inside a child band. -/
  | rawSame
  /-- Label by the raw key for rays crossing a child band boundary. -/
  | rawCross
  deriving DecidableEq

/-- Exact key used to label a marker under `rule`. -/
@[expose] def markerLabelKey {n : ℕ} (X : List (Fin n)) (rule : MarkerLabelRule)
    (p : Point n) : Fin n :=
  match rule with
  | .target => p.1
  | .rawSame | .rawCross => accessColAt X p

/-- On parent band `K` this is the child band relative to its first child band. Clipping gives a
monotone map on the entire fine key order. -/
@[expose] def localChildBand {n : ℕ} (D d K : ℕ) [NeZero d] (x : Fin n) : Fin d :=
  ⟨min (d - 1) (uniformKeyBand D x - K * d),
    lt_of_le_of_lt (min_le_left ..) (Nat.sub_lt (NeZero.pos d) zero_lt_one)⟩

theorem localChildBand_monotone {n : ℕ} (D d K : ℕ) [NeZero d] :
    Monotone (@localChildBand n D d K _) :=
  fun _ _ hxy => min_le_min_left _ (Nat.sub_le_sub_right (Nat.div_le_div_right hxy) _)

/-- Two keys inside the same parent band `K` with equal clipped `localChildBand` lie in the same
child uniform key band. -/
theorem childBand_eq_of_localChildBand_eq {n : ℕ} {D d K : ℕ} [NeZero d]
    {x y : Fin n} (hx : uniformKeyBand (D * d) x = K)
    (hy : uniformKeyBand (D * d) y = K)
    (h : localChildBand D d K x = localChildBand D d K y) :
    uniformKeyBand D x = uniformKeyBand D y := by
  rw [uniformKeyBand_mul, Nat.div_eq_iff (NeZero.pos d)] at hx hy
  have hval := congrArg Fin.val h
  simp only [localChildBand] at hval
  omega

/-- Two disjoint rightward rays that each cross a child key-band boundary cannot start in the
same child uniform key band. -/
theorem rawBand_ne_of_crossing {n : ℕ} {X : List (Fin n)} {D : ℕ}
    {p q : Point n} (hp : uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1)
    (hq : uniformKeyBand D (accessColAt X q) < uniformKeyBand D q.1)
    (hdisj : RightRaysDisjoint X p q) :
    uniformKeyBand D (accessColAt X p) ≠ uniformKeyBand D (accessColAt X q) := by
  intro heq
  exact hdisj.elim (fun h => not_le_of_gt (heq ▸ hp) (Nat.div_le_div_right h))
    (fun h => not_le_of_gt (heq.symm ▸ hq) (Nat.div_le_div_right h))

/-- The marker piece coefficient depends only on the forbidden permutation's size. -/
@[expose] def markerPieceConstant (s : ℕ) : ℕ :=
  columnPatternRectangularConstant (s * 2) (s * 7) + 1

end Cslib.DataStructure.SplayTree.Geometry
