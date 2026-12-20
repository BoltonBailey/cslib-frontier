/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.DatedBarrier
public import CslibFrontier.Foundations.Combinatorics.IntervalBundling
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting

/-!
# Extended representative rays and parent interval bundling

This module provides doubled-integer extended rightward rays, the `IsParentFilteredFamily`
predicate for parent-grid coarsening, greedy interval bundlings at each parent source vertex
preserving `IsCoarseRightwardFamily` and child-time-band injectivity, and dated-barrier contact
charging for interior shared bundles (using `NoOriginalInSlab` and `exists_touch_in_earlier_slab`
from `DatedBarrier`).

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.extendedRepresentativeLeft`,
  `Cslib.DataStructure.SplayTree.Geometry.extendedRepresentativeRight`: doubled integer endpoints
  of a point's extended rightward ray.
* `Cslib.DataStructure.SplayTree.Geometry.IsParentFilteredFamily`: parent-grid empty-source,
  receipt-after, and key-band injectivity assumptions on a child coarse rightward family.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.child_vertex_eq_of_parent_vertex_eq`: parent vertex and
  child band determine child source vertex.
* `Cslib.DataStructure.SplayTree.Geometry.exists_parent_intervalBundling`: greedy interval
  bundling at a parent source vertex.
* `Cslib.DataStructure.SplayTree.Geometry.outgoing_point_eq_of_key_eq`,
  `Cslib.DataStructure.SplayTree.Geometry.exists_touch_of_interior_shared_bundle`: uniqueness of
  outgoing points across a slab and dated-barrier touch for interior shared bundles.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib

/-! ### Extended representative rays -/

/-- Twice the ray's left endpoint, extended to half a key before its parent band's first key.
Integer coordinates avoid boundary exceptions at the first key band. -/
@[expose] def extendedRepresentativeLeft {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) : ℤ :=
  min (2 * (accessColAt X p).val)
    (2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) - 1)

/-- Twice the ray's right endpoint. -/
@[expose] def extendedRepresentativeRight {n : ℕ} (p : Point n) : ℤ := 2 * p.1.val

private theorem extendedRepresentative_contains_first {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) :
    extendedRepresentativeLeft X W p < 2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ∧
      2 * ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ extendedRepresentativeRight p := by
  have : ((uniformKeyBand W p.1 * W : ℕ) : ℤ) ≤ p.1.val :=
    Int.ofNat_le.mpr (Nat.div_mul_le_self p.1.val W)
  unfold extendedRepresentativeLeft extendedRepresentativeRight
  exact ⟨(min_le_right _ _).trans_lt (by omega), by omega⟩

theorem extendedRepresentative_proper {n : ℕ} (X : List (Fin n)) (W : ℕ)
    (p : Point n) : extendedRepresentativeLeft X W p < extendedRepresentativeRight p :=
  (extendedRepresentative_contains_first X W p).1.trans_le
    (extendedRepresentative_contains_first X W p).2

private theorem rightRaysDisjoint_of_extended {n : ℕ} {X : List (Fin n)} {W : ℕ}
    {p q : Point n}
    (h : extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p) :
    RightRaysDisjoint X p q := by
  have step (a b : Point n)
      (hab : extendedRepresentativeRight a ≤ extendedRepresentativeLeft X W b) :
      a.1 ≤ accessColAt X b := by
    have := hab.trans (min_le_left _ _)
    change 2 * (a.1.val : ℤ) ≤ 2 * ((accessColAt X b).val : ℤ) at this
    exact Fin.le_def.mpr (by omega)
  exact h.imp (step p q) (step q p)

private theorem extendedRepresentative_disjoint {n : ℕ} {X : List (Fin n)}
    {W : ℕ} (hW : 0 < W) {p q : Point n}
    (hp : accessColAt X p < p.1) (hq : accessColAt X q < q.1)
    (hdisj : RightRaysDisjoint X p q)
    (hband : uniformKeyBand W p.1 ≠ uniformKeyBand W q.1) :
    extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p := by
  have hfwd (a b : Point n) (hb : accessColAt X b < b.1) (hab : a.1 ≤ accessColAt X b)
      (hne : uniformKeyBand W a.1 ≠ uniformKeyBand W b.1) :
      extendedRepresentativeRight a ≤ extendedRepresentativeLeft X W b := by
    have hbefore : (a.1.val : ℤ) < ((uniformKeyBand W b.1 * W : ℕ) : ℤ) :=
      Int.ofNat_lt.mpr ((Nat.div_lt_iff_lt_mul hW).mp
        (lt_of_le_of_ne (uniformKeyBand_monotone W (hab.trans_lt hb).le) hne))
    have hab' : (a.1.val : ℤ) ≤ (accessColAt X b).val := Int.ofNat_le.mpr hab
    dsimp only [extendedRepresentativeLeft, extendedRepresentativeRight]
    exact le_min (by omega) (by omega)
  exact hdisj.imp (fun h => hfwd p q hq h hband) (fun h => hfwd q p hp h hband.symm)

/-! ### Parent-filtered families, interval bundling, and dated-barrier charge -/

/-- Parent-grid filtering assumptions on a child family `E` when coarsening width from `D` to
`D * d`. -/
structure IsParentFilteredFamily {n : ℕ} (X : List (Fin n)) (D d : ℕ) (G : History n)
    (E : Finset (Point n)) : Prop where
  /-- Every member's parent coarse source cell is unoccupied in `uniformOccupied X (D * d)`. -/
  source_empty : ∀ p ∈ E, sourceCell G (D * d) p ∉ uniformOccupied X (D * d)
  /-- Every member's receipt parent time band strictly exceeds its parent source time band. -/
  receipt_after : ∀ p ∈ E, sourceBand G (D * d) p < uniformTimeBand (D * d) p.2
  /-- Within each child source vertex, members occupy distinct parent coarse key bands. -/
  key_band_inj : ∀ p ∈ E, ∀ q ∈ E,
    sourceVertex X D G p = sourceVertex X D G q →
    uniformKeyBand (D * d) p.1 = uniformKeyBand (D * d) q.1 → p = q

/-- Any subset of a parent-filtered family remains parent-filtered. -/
theorem IsParentFilteredFamily.mono {n : ℕ} {X : List (Fin n)} {D d : ℕ}
    {G : History n} {E E' : Finset (Point n)}
    (hF : IsParentFilteredFamily X D d G E) (hsub : E' ⊆ E) :
    IsParentFilteredFamily X D d G E' where
  source_empty := fun p hp => hF.source_empty p (hsub hp)
  receipt_after := fun p hp => hF.receipt_after p (hsub hp)
  key_band_inj := fun p hp q hq => hF.key_band_inj p (hsub hp) q (hsub hq)

/-- In each fixed child time band, one empty parent gap has only one child source gap. Both empty
parent cells are explicit because a child empty cell may become occupied after coarsening. -/
theorem child_vertex_eq_of_parent_vertex_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {D d : ℕ} {p q : Point n}
    (hp : sourceCell G (D * d) p ∉ uniformOccupied X (D * d))
    (hq : sourceCell G (D * d) q ∉ uniformOccupied X (D * d))
    (hchild : sourceBand G D p = sourceBand G D q)
    (hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q) :
    sourceVertex X D G p = sourceVertex X D G q := by
  have hgap := sameEmptyGap_of_sourceVertex_eq hp hq hparent
  rw [uniformOccupied_mul, uniformKeyBand_mul, uniformKeyBand_mul, sourceBand_mul] at hgap
  have hchildGap := sameEmptyGap_of_image_refinement (uniformOccupied X D)
    (· / d) (· / d) (fun _ _ h => Nat.div_le_div_right h) hgap
  exact Prod.ext hchild (by simpa only [sourceVertex, hchild] using hchildGap.2.2)

/-- Extended intervals in one parent vertex with the same child time band are disjoint after taking
one target per child vertex and parent key band. -/
theorem extendedRepresentative_disjoint_of_same_parent_child {n : ℕ} {X : List (Fin n)}
    {G : History n} {D d : ℕ} [NeZero d] {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hF : IsParentFilteredFamily X D d G E)
    {p q : Point n} (hp : p ∈ E) (hq : q ∈ E) (hpq : p ≠ q)
    (hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q)
    (hchild : sourceBand G D p = sourceBand G D q) :
    extendedRepresentativeRight p ≤ extendedRepresentativeLeft X (D * d) q ∨
      extendedRepresentativeRight q ≤ extendedRepresentativeLeft X (D * d) p := by
  have hv := child_vertex_eq_of_parent_vertex_eq
    (hF.source_empty p hp) (hF.source_empty q hq) hchild hparent
  exact extendedRepresentative_disjoint (Nat.mul_pos hE.width_pos (NeZero.pos d))
    (hE.rightward p hp) (hE.rightward q hq) (hE.rays_disjoint p hp q hq hpq hv)
    (fun h => hpq (hF.key_band_inj p hp q hq hv h))

/-- At one parent source vertex, greedily bundle the actual extended rays. The selected actual
representatives satisfy both parent-family conditions, and each child time band contributes at
most one interval to each bundle. -/
theorem exists_parent_intervalBundling {n : ℕ} {X : List (Fin n)} {G : History n}
    {D d : ℕ} [NeZero d] {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) (hF : IsParentFilteredFamily X D d G E)
    (hvertex : ∀ p ∈ E, ∀ q ∈ E,
      sourceVertex X (D * d) G p = sourceVertex X (D * d) G q) :
    ∃ B : IntervalBundling E (extendedRepresentativeLeft X (D * d))
        extendedRepresentativeRight,
      IsCoarseRightwardFamily X (D * d) G B.representatives ∧
      ∀ c, Set.InjOn (sourceBand G D) (B.bundle c) := by
  classical
  obtain ⟨B⟩ := exists_intervalBundling E (extendedRepresentativeLeft X (D * d))
    extendedRepresentativeRight (fun p _ => extendedRepresentative_proper X (D * d) p)
  exact ⟨B,
    { width_pos := Nat.mul_pos hE.width_pos (NeZero.pos d)
      subset_strictlyVisible := B.representatives_subset.trans hE.subset_strictlyVisible
      rightward := fun p hp => hE.rightward p (B.representatives_subset hp)
      source_empty := fun p hp => hF.source_empty p (B.representatives_subset hp)
      receipt_after := fun p hp => hF.receipt_after p (B.representatives_subset hp)
      rays_disjoint := fun p hp q hq hpq _ =>
        rightRaysDisjoint_of_extended (B.representatives_disjoint p hp q hq hpq)
      key_band_inj := fun p hp q hq _ hband => B.band_injOn
        (fun p => uniformKeyBand (D * d) p.1) (fun K => 2 * ((K * (D * d) : ℕ) : ℤ))
        (fun p _ => extendedRepresentative_contains_first X (D * d) p) hp hq hband },
    fun c => B.source_injOn_bundle _ (fun p hp q hq hpq =>
      extendedRepresentative_disjoint_of_same_parent_child hE hF hp hq hpq (hvertex p hp q hq)) c⟩

/-- An exact key has at most one outgoing point of `G` whose previous date is at or before the end
of a slab and whose receipt is after that slab. -/
theorem outgoing_point_eq_of_key_eq {n : ℕ} {G : History n} {p q : Point n}
    (hp : p ∈ G) (hq : q ∈ G) {hi : ℤ}
    (hps : colHeightBelow G p.1 p.2 ≤ hi) (hqs : colHeightBelow G q.1 q.2 ≤ hi)
    (hpt : hi < p.2) (hqt : hi < q.2) (hkey : p.1 = q.1) : p = q := by
  have hle {a b : Point n} (hb : b ∈ G) (ha : colHeightBelow G a.1 a.2 ≤ hi) (hbt : hi < b.2)
      (hk : a.1 = b.1) : a.2 ≤ b.2 := by_contra fun h =>
    not_le_of_gt (ha.trans_lt hbt)
      (le_colHeightBelow_of_mem (hk ▸ hb : (a.1, b.2) ∈ G) (lt_of_not_ge h))
  exact Prod.ext hkey (le_antisymm (hle hq hps hqt hkey) (hle hp hqs hpt hkey.symm))

/-- Bracketing shared bundles force an actual contact in the earlier child source slab. -/
theorem exists_touch_of_interior_shared_bundle {n : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) {W : ℕ} {E : Finset (Point n)}
    (B : IntervalBundling E (extendedRepresentativeLeft X W) extendedRepresentativeRight)
    {κ : Type*} (source : Point n → κ)
    (hdisjoint : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → source p = source q →
      extendedRepresentativeRight p ≤ extendedRepresentativeLeft X W q ∨
        extendedRepresentativeRight q ≤ extendedRepresentativeLeft X W p)
    {c₀ c₁ c₂ p₀ p₁ p₂ q₁ q₂ : Point n}
    (hp₀ : p₀ ∈ B.bundle c₀) (hp₁ : p₁ ∈ B.bundle c₁)
    (hp₂ : p₂ ∈ B.bundle c₂) (hq₁ : q₁ ∈ B.bundle c₁) (hq₂ : q₂ ∈ B.bundle c₂)
    (hc₀₁ : extendedRepresentativeRight c₀ < extendedRepresentativeRight c₁)
    (hc₁₂ : extendedRepresentativeRight c₁ < extendedRepresentativeRight c₂)
    (hsource₀₁ : source p₀ = source p₁) (hsource₁₂ : source q₁ = source q₂)
    {lo hi : ℤ} (hlo : 0 < lo)
    (hp₀lo : lo ≤ colHeightBelow G p₀.1 p₀.2) (hp₂lo : lo ≤ colHeightBelow G p₂.1 p₂.2)
    (hp₀hi : colHeightBelow G p₀.1 p₀.2 ≤ hi) (hp₂hi : colHeightBelow G p₂.1 p₂.2 ≤ hi)
    (hqh : hi < colHeightBelow G q₁.1 q₁.2)
    (hempty : NoOriginalInSlab X hi (colHeightBelow G q₁.1 q₁.2) p₀.1 p₂.1) :
    ∃ v, lo ≤ v ∧ v ≤ hi ∧ (q₁.1, v) ∈ G := by
  obtain ⟨hleft, hright⟩ := B.shared_bundle_bracket source hdisjoint
    hp₀ hp₁ hp₂ hq₁ hq₂ hc₀₁ hc₁₂ hsource₀₁ hsource₁₂
  simp only [extendedRepresentativeRight] at hleft hright
  exact exists_touch_in_earlier_slab hG hlo (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
    (colHeightBelow_mem_of_pos (by omega)).1 (colHeightBelow_mem_of_pos (by omega)).1
    hp₀lo hp₂lo hp₀hi hp₂hi (colHeightBelow_mem_of_pos (by omega)).1 hqh hempty

end Cslib.DataStructure.SplayTree.Geometry
