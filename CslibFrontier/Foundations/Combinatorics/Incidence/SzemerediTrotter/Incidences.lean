/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.CrossingNumber
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.PlaneSegment
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Szemerédi–Trotter Point–Line Incidence Bound, `k`-Rich Lines, and Elekes Sum–Product

Defines affine lines in `ℝ²` (`AffineLineR2`), point–line incidence counts (`incidenceCount`),
and `k`-rich line sets (`richLines`), then proves the Szemerédi–Trotter incidence bound via
Székely's crossing-number argument (`CrossingNumber`), its `k`-rich lines corollary, and
Elekes's unconditional `Ω(|A|^(5/4))` sum–product lower bound
([SzemerediTrotter1983]; [Szekely1997]; [Elekes1997]).

## Main definitions

* `Cslib.Incidence.AffineLineR2`: non-vertical (`y = m * x + c`) or vertical (`x = x₀`) affine
  line in `ℝ²`.
* `Cslib.Incidence.AffineLineR2.Contains`: incidence predicate for a point on an affine line.
* `Cslib.Incidence.incidenceCount`: number of point–line incidences between finite sets `P` and `L`.
* `Cslib.Incidence.richLines`: lines in `L` incident to at least `k` points of `P`.

## Main results

* `Cslib.Incidence.szemerediTrotter_incidences_le_cube`: exact polynomial form
  `(I - |L| - 4|P|) ^ 3 ≤ 32 * |L| ^ 2 * |P| ^ 2`.
* `Cslib.Incidence.szemerediTrotter_incidences_le`:
  `I(P, L) ≤ 32 ^ (1/3) * |L| ^ (2/3) * |P| ^ (2/3) + 4|P| + |L|`.
* `Cslib.Incidence.richLines_card_le`: `m_k ≤ 256 |P|^2 / (k - 1)^3 + 8 |P| / (k - 1)` for `2 ≤ k`.
* `Cslib.Incidence.elekes_sum_product_ge`:
  `(3 / 8) * |A| ^ (5 / 4) ≤ max |A + A| |A * A|` for every finite `A : Finset ℝ`.

## Implementation notes

* Given `(P, L)`, each line `ℓ ∈ L` contributes consecutive segments between its points sorted by
  a 1D line coordinate (`x` for non-vertical lines, `y` for vertical lines), producing a
  straight-line drawing with at least `I(P, L) - |L|` edges and at most `|L| (|L| - 1) / 2`
  crossings.
-/

open scoped Pointwise

namespace Cslib.Incidence

/-! ### Affine lines, incidences, and `k`-rich lines -/

/-- An affine line in `ℝ²`, either non-vertical `y = slope * x + intercept` or
vertical `x = x₀`. -/
public inductive AffineLineR2 : Type
  | nonvert (slope intercept : ℝ)
  | vert (x₀ : ℝ)

/-- Incidence predicate for a point `(x, y)` lying on an affine line `ℓ`. -/
public def AffineLineR2.Contains (ℓ : AffineLineR2) (p : ℝ × ℝ) : Prop :=
  match ℓ with
  | .nonvert m c => p.2 = m * p.1 + c
  | .vert x₀ => p.1 = x₀

@[simp]
public theorem AffineLineR2.contains_nonvert_iff (m c : ℝ) (p : ℝ × ℝ) :
    (AffineLineR2.nonvert m c).Contains p ↔ p.2 = m * p.1 + c :=
  Iff.rfl

@[simp]
public theorem AffineLineR2.contains_vert_iff (x₀ : ℝ) (p : ℝ × ℝ) :
    (AffineLineR2.vert x₀).Contains p ↔ p.1 = x₀ :=
  Iff.rfl

/-- Two distinct points in `ℝ²` determine a unique `AffineLineR2`. -/
public theorem affineLineR2_eq_of_contains_two {ℓ₁ ℓ₂ : AffineLineR2} {p q : ℝ × ℝ} (hpq : p ≠ q)
    (h1p : ℓ₁.Contains p) (h1q : ℓ₁.Contains q)
    (h2p : ℓ₂.Contains p) (h2q : ℓ₂.Contains q) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | nonvert m₁ c₁ =>
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      simp only [AffineLineR2.contains_nonvert_iff] at h1p h1q h2p h2q
      have hne_x : p.1 ≠ q.1 := fun hx => hpq (Prod.ext hx (by rw [h1p, h1q, hx]))
      have hm : m₁ = m₂ := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (m₁ - m₂) * (q.1 - p.1) = 0)).resolve_right (sub_ne_zero.mpr hne_x.symm))
      rw [hm] at h1p ⊢
      exact congrArg (AffineLineR2.nonvert m₂) (by linarith)
    | vert x₂ =>
      simp only [AffineLineR2.contains_nonvert_iff,
        AffineLineR2.contains_vert_iff] at h1p h1q h2p h2q
      exact absurd (Prod.ext (h2p.trans h2q.symm) (by rw [h1p, h1q, h2p, h2q])) hpq
  | vert x₁ =>
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      simp only [AffineLineR2.contains_nonvert_iff,
        AffineLineR2.contains_vert_iff] at h1p h1q h2p h2q
      exact absurd (Prod.ext (h1p.trans h1q.symm) (by rw [h2p, h2q, h1p, h1q])) hpq
    | vert x₂ =>
      exact congrArg AffineLineR2.vert (h1p.symm.trans h2p)

open Classical in
/-- Number of point-line incidences between a finite point set `P` and a finite line set `L`. -/
public noncomputable def incidenceCount (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2) : ℕ :=
  ((P ×ˢ L).filter fun pl => pl.2.Contains pl.1).card

/-- `incidenceCount P L` equals the sum over lines `ℓ ∈ L` of the number of points in `P` lying
on `ℓ`. -/
public theorem incidenceCount_eq_sum_lines (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2)
    [∀ (ℓ : AffineLineR2) (p : ℝ × ℝ), Decidable (ℓ.Contains p)] :
    incidenceCount P L = ∑ ℓ ∈ L, (P.filter fun p => ℓ.Contains p).card := by
  classical
  dsimp only [incidenceCount]
  rw [Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp_rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp_all

open Classical in
/-- The subset of lines in `L` containing at least `k` points of `P`. -/
public noncomputable def richLines (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2)
    (k : ℕ) : Finset AffineLineR2 :=
  L.filter fun ℓ => k ≤ (P.filter fun p => ℓ.Contains p).card

/-- Membership characterization for `richLines`. -/
public theorem mem_richLines_iff (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2) (k : ℕ)
    (ℓ : AffineLineR2) [DecidablePred ℓ.Contains] :
    ℓ ∈ richLines P L k ↔ ℓ ∈ L ∧ k ≤ (P.filter fun p => ℓ.Contains p).card := by
  classical
  dsimp only [richLines]
  rw [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  convert Iff.rfl

/-! ### Line-graph construction for Székely's proof -/

private def affineLineCoord (ℓ : AffineLineR2) (p : ℝ × ℝ) : ℝ :=
  match ℓ with
  | .nonvert _ _ => p.1
  | .vert _ => p.2

private theorem eq_of_contains_of_affineLineCoord_eq {ℓ : AffineLineR2} {p q : ℝ × ℝ}
    (hp : ℓ.Contains p) (hq : ℓ.Contains q)
    (hc : affineLineCoord ℓ p = affineLineCoord ℓ q) : p = q := by
  cases ℓ with
  | nonvert m c =>
    dsimp only [AffineLineR2.Contains, affineLineCoord] at hp hq hc
    exact Prod.ext hc (by rw [hp, hq, hc])
  | vert x₀ => exact Prod.ext (hp.trans hq.symm) hc

private theorem contains_convex_of_contains {ℓ : AffineLineR2} {a b : ℝ × ℝ}
    (ha : ℓ.Contains a) (hb : ℓ.Contains b) (t : ℝ) :
    ℓ.Contains ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) := by
  cases ℓ <;> simp only [AffineLineR2.Contains] at ha hb ⊢ <;> rw [ha, hb] <;> ring

private theorem affineLineCoord_convex (ℓ : AffineLineR2) (a b : ℝ × ℝ) (t : ℝ) :
    affineLineCoord ℓ ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) =
      (1 - t) * affineLineCoord ℓ a + t * affineLineCoord ℓ b := by
  cases ℓ <;> dsimp only [affineLineCoord]

private theorem openSeg_affineLineCoord_between {ℓ : AffineLineR2} {a b q : ℝ × ℝ}
    (ha : ℓ.Contains a) (hb : ℓ.Contains b)
    (hlt : affineLineCoord ℓ a < affineLineCoord ℓ b) (hq : q ∈ openSegment ℝ a b) :
    ℓ.Contains q ∧ affineLineCoord ℓ a < affineLineCoord ℓ q ∧
      affineLineCoord ℓ q < affineLineCoord ℓ b := by
  rcases PlanarEuler.mem_openSegment_prod_iff.mp hq with ⟨t, ht0, ht1, rfl⟩
  rw [affineLineCoord_convex]
  exact ⟨contains_convex_of_contains ha hb t, by nlinarith, by nlinarith⟩

open Classical in
private noncomputable def lineVerts (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) : Finset ↥P :=
  Finset.univ.filter fun u : ↥P => ℓ.Contains u.val

open Classical in
private theorem lineVerts_sorted_spec (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    ∃ g : Fin (lineVerts P ℓ).card → ↥P,
      (∀ i, g i ∈ lineVerts P ℓ) ∧ Function.Injective g ∧
      (∀ i j, i < j → affineLineCoord ℓ (g i).val < affineLineCoord ℓ (g j).val) ∧
      (∀ x ∈ lineVerts P ℓ, ∃ i, g i = x) :=
  PlanarEuler.sortedFinsetFun (lineVerts P ℓ) (fun u => affineLineCoord ℓ u.val)
    fun _ hu _ hv heq =>
      Subtype.ext (eq_of_contains_of_affineLineCoord_eq (Finset.mem_filter.mp hu).2
        (Finset.mem_filter.mp hv).2 heq)

private noncomputable def lineSorted (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    Fin (lineVerts P ℓ).card → ↥P :=
  Classical.choose (lineVerts_sorted_spec P ℓ)

private theorem lineSorted_mem (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    (i : Fin (lineVerts P ℓ).card) : lineSorted P ℓ i ∈ lineVerts P ℓ :=
  (Classical.choose_spec (lineVerts_sorted_spec P ℓ)).1 i

private theorem lineSorted_contains (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    (i : Fin (lineVerts P ℓ).card) : ℓ.Contains (lineSorted P ℓ i).val := by
  classical
  exact (Finset.mem_filter.mp (lineSorted_mem P ℓ i)).2

private theorem lineSorted_inj (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    Function.Injective (lineSorted P ℓ) :=
  (Classical.choose_spec (lineVerts_sorted_spec P ℓ)).2.1

private theorem lineSorted_strictMono (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    {i j : Fin (lineVerts P ℓ).card} (hij : i < j) :
    affineLineCoord ℓ (lineSorted P ℓ i).val < affineLineCoord ℓ (lineSorted P ℓ j).val :=
  (Classical.choose_spec (lineVerts_sorted_spec P ℓ)).2.2.1 i j hij

private theorem lineSorted_mono (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    {i j : Fin (lineVerts P ℓ).card} (hij : i ≤ j) :
    affineLineCoord ℓ (lineSorted P ℓ i).val ≤ affineLineCoord ℓ (lineSorted P ℓ j).val :=
  (eq_or_lt_of_le hij).elim (fun h => h ▸ le_rfl) (fun h => (lineSorted_strictMono P ℓ h).le)

private theorem lineSorted_surj (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    {x : ↥P} (hx : x ∈ lineVerts P ℓ) : ∃ i, lineSorted P ℓ i = x :=
  (Classical.choose_spec (lineVerts_sorted_spec P ℓ)).2.2.2 x hx

private noncomputable def lineSeg (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    (i : Fin ((lineVerts P ℓ).card - 1)) : Sym2 ↥P :=
  s(lineSorted P ℓ ⟨i.val, by omega⟩, lineSorted P ℓ ⟨i.val + 1, by omega⟩)

open Classical in
private noncomputable def lineEdges (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) : Finset (Sym2 ↥P) :=
  Finset.univ.image (lineSeg P ℓ)

private theorem lineSeg_injective (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    Function.Injective (lineSeg P ℓ) := by
  intro i j hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (lineSorted_inj P ℓ h1))
  · have hi1 := lineSorted_strictMono P ℓ (i := ⟨i.val, by omega⟩) (j := ⟨i.val + 1, by omega⟩)
      (Fin.mk_lt_mk.mpr (by omega))
    have hj1 := lineSorted_strictMono P ℓ (i := ⟨j.val, by omega⟩) (j := ⟨j.val + 1, by omega⟩)
      (Fin.mk_lt_mk.mpr (by omega))
    rw [h1, h2] at hi1
    exact absurd hi1 hj1.not_gt

private theorem lineEdges_card (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    (lineEdges P ℓ).card = (lineVerts P ℓ).card - 1 := by
  classical
  rw [lineEdges, Finset.card_image_of_injective _ (lineSeg_injective P ℓ), Finset.card_univ,
    Fintype.card_fin]

private theorem lineVerts_card (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) :
    (lineVerts P ℓ).card =
      (@Finset.filter _ (fun p => ℓ.Contains p) (Classical.decPred _) P).card := by
  classical
  refine Finset.card_bij (fun u _ => u.val)
    (fun u hu => Finset.mem_filter.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩)
    (fun _ _ _ _ h => Subtype.ext h) ?_
  intro p hp
  obtain ⟨hpP, hpc⟩ := Finset.mem_filter.mp hp
  exact ⟨⟨p, hpP⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩, rfl⟩

private theorem lineEdges_disjoint (P : Finset (ℝ × ℝ)) {ℓ₁ ℓ₂ : AffineLineR2} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (lineEdges P ℓ₁) (lineEdges P ℓ₂) := by
  classical
  refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
  rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
  rcases Finset.mem_image.mp he₂ with ⟨i₂, _, heq⟩
  let u := lineSorted P ℓ₁ ⟨i₁.val, by omega⟩
  let v := lineSorted P ℓ₁ ⟨i₁.val + 1, by omega⟩
  have huv : u.val ≠ v.val := fun h =>
    (lineSorted_strictMono P ℓ₁ (i := ⟨i₁.val, by omega⟩) (j := ⟨i₁.val + 1, by omega⟩)
      (Fin.mk_lt_mk.mpr (by omega))).ne (congrArg (affineLineCoord ℓ₁) h)
  have hmem (ℓ : AffineLineR2) (i : Fin ((lineVerts P ℓ).card - 1)) :
      ∀ x ∈ lineSeg P ℓ i, ℓ.Contains x.val := fun x hx =>
    (Sym2.mem_iff.mp hx).elim (· ▸ lineSorted_contains P ℓ _) (· ▸ lineSorted_contains P ℓ _)
  exact hne (affineLineR2_eq_of_contains_two huv
    (hmem ℓ₁ i₁ u (Sym2.mem_mk_left _ _)) (hmem ℓ₁ i₁ v (Sym2.mem_mk_right _ _))
    (hmem ℓ₂ i₂ u (heq.symm ▸ Sym2.mem_mk_left _ _))
    (hmem ℓ₂ i₂ v (heq.symm ▸ Sym2.mem_mk_right _ _)))

private theorem lineEdges_ne_of_mem (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2) {u v : ↥P}
    (he : s(u, v) ∈ lineEdges P ℓ) : u ≠ v := by
  classical
  rintro rfl
  rcases Finset.mem_image.mp he with ⟨i, _, hi⟩
  have hne := (lineSorted_strictMono P ℓ (i := ⟨i.val, by omega⟩) (j := ⟨i.val + 1, by omega⟩)
    (Fin.mk_lt_mk.mpr (by omega))).ne
  rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact hne (congrArg (fun x : ↥P => affineLineCoord ℓ x.val) (h1.trans h2.symm))

private theorem lineSeg_openSeg_between (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    (i : Fin ((lineVerts P ℓ).card - 1)) {q : ℝ × ℝ}
    (hq : q ∈ openSegment ℝ (lineSorted P ℓ ⟨i.val, by omega⟩).val
      (lineSorted P ℓ ⟨i.val + 1, by omega⟩).val) :
    ℓ.Contains q ∧
      affineLineCoord ℓ (lineSorted P ℓ ⟨i.val, by omega⟩).val < affineLineCoord ℓ q ∧
      affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨i.val + 1, by omega⟩).val :=
  openSeg_affineLineCoord_between (lineSorted_contains P ℓ _) (lineSorted_contains P ℓ _)
    (lineSorted_strictMono P ℓ (Fin.mk_lt_mk.mpr (by omega))) hq

private theorem lineEdges_no_vertex_on_edge (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    (u v w : ↥P) (he : s(u, v) ∈ lineEdges P ℓ) : w.val ∉ openSegment ℝ u.val v.val := by
  classical
  intro hw
  rcases Finset.mem_image.mp he with ⟨i, _, hi⟩
  have hq : w.val ∈ openSegment ℝ (lineSorted P ℓ ⟨i.val, by omega⟩).val
      (lineSorted P ℓ ⟨i.val + 1, by omega⟩).val :=
    (Sym2.eq_iff.mp hi).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hw)
      (fun ⟨h1, h2⟩ => by rwa [openSegment_symm, h1, h2])
  obtain ⟨hw_c, hw_lo, hw_hi⟩ := lineSeg_openSeg_between P ℓ i hq
  rcases lineSorted_surj P ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_c⟩) with ⟨j, rfl⟩
  have hj_gt : i.val < j.val := not_le.mp fun h =>
    not_le.mpr hw_lo (lineSorted_mono P ℓ (i := j) (j := ⟨i.val, by omega⟩) (Fin.mk_le_mk.mpr h))
  have hj_lt : j.val < i.val + 1 := not_le.mp fun h =>
    not_le.mpr hw_hi
      (lineSorted_mono P ℓ (i := ⟨i.val + 1, by omega⟩) (j := j) (Fin.mk_le_mk.mpr h))
  omega

private theorem lineSeg_unique_of_between (P : Finset (ℝ × ℝ)) (ℓ : AffineLineR2)
    {q : ℝ × ℝ} {a b : Fin ((lineVerts P ℓ).card - 1)}
    (halo : affineLineCoord ℓ (lineSorted P ℓ ⟨a.val, by omega⟩).val < affineLineCoord ℓ q)
    (hahi : affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨a.val + 1, by omega⟩).val)
    (hblo : affineLineCoord ℓ (lineSorted P ℓ ⟨b.val, by omega⟩).val < affineLineCoord ℓ q)
    (hbhi : affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨b.val + 1, by omega⟩).val) :
    a = b := by
  have hnot_lt {x y : Fin ((lineVerts P ℓ).card - 1)}
      (hx : affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨x.val + 1, by omega⟩).val)
      (hy : affineLineCoord ℓ (lineSorted P ℓ ⟨y.val, by omega⟩).val < affineLineCoord ℓ q) :
      ¬ x.val < y.val := fun hlt =>
    not_le.mpr (hy.trans hx)
      (lineSorted_mono P ℓ (i := ⟨x.val + 1, by omega⟩) (j := ⟨y.val, by omega⟩)
        (Fin.mk_le_mk.mpr (by omega)))
  exact Fin.ext (le_antisymm (not_lt.mp (hnot_lt hbhi halo)) (not_lt.mp (hnot_lt hahi hblo)))

private theorem exists_lineGraph_of_incidence (P : Finset (ℝ × ℝ))
    (L : Finset AffineLineR2) :
    ∃ (G : SimpleGraph ↥P) (_ : DecidableRel G.Adj) (D : StraightLineDrawing ↥P G),
      (incidenceCount P L : ℤ) - L.card ≤ G.edgeFinset.card ∧
      2 * D.crossingCount ≤ L.card * (L.card - 1) := by
  classical
  let E : Finset (Sym2 ↥P) := L.biUnion (lineEdges P)
  let G : SimpleGraph ↥P := SimpleGraph.fromEdgeSet (E : Set (Sym2 ↥P))
  have hG_mem (e : Sym2 ↥P) : e ∈ G.edgeSet ↔ e ∈ E := by
    induction e using Sym2.ind with | _ u v
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj]
    exact ⟨(·.1), fun h =>
      (Finset.mem_biUnion.mp h).elim fun ℓ ⟨_, hℓ⟩ => ⟨h, lineEdges_ne_of_mem P ℓ hℓ⟩⟩
  have hG_sub (inst : Fintype ↑G.edgeSet) (e : Sym2 ↥P)
      (he : e ∈ @SimpleGraph.edgeFinset _ G inst) : e ∈ E :=
    (hG_mem e).mp ((@SimpleGraph.mem_edgeFinset _ G e inst).mp he)
  let D : StraightLineDrawing ↥P G := ⟨Subtype.val, Subtype.val_injective, fun u v w hadj => by
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    rcases Finset.mem_biUnion.mp hadj.1 with ⟨ℓ, _, hℓ⟩
    exact lineEdges_no_vertex_on_edge P ℓ u v w hℓ⟩
  have hedge_lb : (incidenceCount P L : ℤ) - L.card ≤ G.edgeFinset.card := by
    rw [show G.edgeFinset = E from Finset.ext fun e => by rw [SimpleGraph.mem_edgeFinset, hG_mem],
      Finset.card_biUnion fun _ _ _ _ hne => lineEdges_disjoint P hne,
      incidenceCount_eq_sum_lines, Finset.sum_congr rfl fun ℓ _ => (lineVerts_card P ℓ).symm]
    push_cast
    have hs : ∑ ℓ ∈ L, (((lineVerts P ℓ).card : ℤ) - 1) ≤ ∑ ℓ ∈ L, ((lineEdges P ℓ).card : ℤ) :=
      Finset.sum_le_sum fun ℓ _ => by
        rw [lineEdges_card P ℓ]
        omega
    rwa [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hs
  let lineOfEdge (e : Sym2 ↥P) : AffineLineR2 :=
    if h : ∃ ℓ ∈ L, e ∈ lineEdges P ℓ then Classical.choose h else AffineLineR2.vert 0
  have hlineOf {e ℓ} (hℓ : ℓ ∈ L) (he : e ∈ lineEdges P ℓ) : lineOfEdge e = ℓ := by
    have hex : ∃ ℓ' ∈ L, e ∈ lineEdges P ℓ' := ⟨ℓ, hℓ, he⟩
    rw [show lineOfEdge e = Classical.choose hex from dite_eq_left hex]
    exact by_contra fun hne =>
      Finset.disjoint_left.mp (lineEdges_disjoint P hne) (Classical.choose_spec hex).2 he
  let pairLines (p : Sym2 (Sym2 ↥P)) : Finset AffineLineR2 := p.toFinset.image lineOfEdge
  let between (ℓ : AffineLineR2) (i : Fin ((lineVerts P ℓ).card - 1)) (q : ℝ × ℝ) : Prop :=
    ℓ.Contains q ∧
      affineLineCoord ℓ (lineSorted P ℓ ⟨i.val, by omega⟩).val < affineLineCoord ℓ q ∧
      affineLineCoord ℓ q < affineLineCoord ℓ (lineSorted P ℓ ⟨i.val + 1, by omega⟩).val
  have hpair_unpack {p : Sym2 (Sym2 ↥P)} (hp : p ∈ D.crossingPairs) :
      ∃ (ℓ₁ ℓ₂ : AffineLineR2) (q : ℝ × ℝ)
        (i₁ : Fin ((lineVerts P ℓ₁).card - 1)) (i₂ : Fin ((lineVerts P ℓ₂).card - 1)),
        ℓ₁ ∈ L ∧ ℓ₂ ∈ L ∧ ℓ₁ ≠ ℓ₂ ∧ p = s(lineSeg P ℓ₁ i₁, lineSeg P ℓ₂ i₂) ∧
        pairLines p = {ℓ₁, ℓ₂} ∧ between ℓ₁ i₁ q ∧ between ℓ₂ i₂ q := by
    induction p using Sym2.ind with | _ e₁ e₂
    obtain ⟨he₁_mem, he₂_mem, hne_e, hcr_e⟩ :=
      (StraightLineDrawing.mem_crossingPairs_mk D e₁ e₂).mp hp
    rcases Finset.mem_biUnion.mp (hG_sub _ _ he₁_mem) with ⟨ℓ₁, h1L, he₁⟩
    rcases Finset.mem_biUnion.mp (hG_sub _ _ he₂_mem) with ⟨ℓ₂, h2L, he₂⟩
    rcases Finset.mem_image.mp he₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨i₂, _, rfl⟩
    rcases (StraightLineDrawing.crosses_mk D _ _ _ _).mp hcr_e with ⟨q, hq₁, hq₂⟩
    have hb₁ : between ℓ₁ i₁ q := lineSeg_openSeg_between P ℓ₁ i₁ hq₁
    have hb₂ : between ℓ₂ i₂ q := lineSeg_openSeg_between P ℓ₂ i₂ hq₂
    have hℓ_ne : ℓ₁ ≠ ℓ₂ := fun h => by
      subst h
      exact hne_e (congrArg (lineSeg P ℓ₁)
        (lineSeg_unique_of_between P ℓ₁ hb₁.2.1 hb₁.2.2 hb₂.2.1 hb₂.2.2))
    have hpl : pairLines s(lineSeg P ℓ₁ i₁, lineSeg P ℓ₂ i₂) = {ℓ₁, ℓ₂} := Finset.ext fun ℓ => by
      simp only [pairLines, Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff,
        Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
      rw [hlineOf h1L he₁, hlineOf h2L he₂]
      simp only [eq_comm]
    exact ⟨ℓ₁, ℓ₂, q, i₁, i₂, h1L, h2L, hℓ_ne, rfl, hpl, hb₁, hb₂⟩
  have hcr_ub : 2 * D.crossingCount ≤ L.card * (L.card - 1) := by
    have hcard_le : D.crossingPairs.card ≤ (L.powersetCard 2).card :=
      Finset.card_le_card_of_injOn pairLines
        (fun p hp => (hpair_unpack hp).elim fun ℓ₁ h => h.elim fun ℓ₂ h => by
          rcases h with ⟨_, _, _, h1L, h2L, hne, _, hpl, _⟩
          exact hpl ▸ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr
            ⟨Finset.insert_subset h1L (Finset.singleton_subset_iff.mpr h2L), Finset.card_pair hne⟩))
        (fun p hp p' hp' hpl => by
          rcases hpair_unpack hp with ⟨ℓ₁, ℓ₂, q, i₁, i₂, _, _, hne, rfl, hpl1, hb1, hb2⟩
          rcases hpair_unpack hp' with ⟨ℓ₁', ℓ₂', q', i₁', i₂', _, _, _, rfl, hpl2, hb1', hb2'⟩
          have heq_set : ({ℓ₁, ℓ₂} : Finset AffineLineR2) = {ℓ₁', ℓ₂'} :=
            hpl1.symm.trans (hpl.trans hpl2)
          have hmem1 : ℓ₁ ∈ ({ℓ₁', ℓ₂'} : Finset AffineLineR2) := heq_set ▸ by simp
          have hmem2 : ℓ₂ ∈ ({ℓ₁', ℓ₂'} : Finset AffineLineR2) := heq_set ▸ by simp
          have hq_in {ℓ : AffineLineR2} (hℓ : ℓ ∈ ({ℓ₁', ℓ₂'} : Finset AffineLineR2)) :
              ℓ.Contains q' :=
            (Finset.mem_insert.mp hℓ).elim (· ▸ hb1'.1)
              (fun h => Finset.mem_singleton.mp h ▸ hb2'.1)
          obtain rfl : q = q' := by_contra fun hqq' =>
            hne (affineLineR2_eq_of_contains_two hqq' hb1.1 (hq_in hmem1) hb2.1 (hq_in hmem2))
          rcases Finset.mem_insert.mp hmem1 with rfl | h1'
          · obtain rfl : ℓ₂ = ℓ₂' := (Finset.mem_insert.mp hmem2).elim
              (fun h => absurd h.symm hne) Finset.mem_singleton.mp
            rw [lineSeg_unique_of_between P ℓ₁ hb1.2.1 hb1.2.2 hb1'.2.1 hb1'.2.2,
              lineSeg_unique_of_between P ℓ₂ hb2.2.1 hb2.2.2 hb2'.2.1 hb2'.2.2]
          · obtain rfl : ℓ₁ = ℓ₂' := Finset.mem_singleton.mp h1'
            obtain rfl : ℓ₂ = ℓ₁' := (Finset.mem_insert.mp hmem2).elim id
              (fun h => absurd (Finset.mem_singleton.mp h).symm hne)
            rw [lineSeg_unique_of_between P ℓ₁ hb1.2.1 hb1.2.2 hb2'.2.1 hb2'.2.2,
              lineSeg_unique_of_between P ℓ₂ hb2.2.1 hb2.2.2 hb1'.2.1 hb1'.2.2, Sym2.eq_swap])
    have hch := hcard_le.trans (by rw [Finset.card_powersetCard, Nat.choose_two_right])
    rw [StraightLineDrawing.crossingCount_eq_card]
    omega
  exact ⟨G, inferInstance, D, by convert hedge_lb, by convert hcr_ub⟩

/-! ### Szemerédi–Trotter incidence and `k`-rich lines bounds -/

/-- Cube-form Szemerédi–Trotter incidence bound ([SzemerediTrotter1983], [Szekely1997]):
for any finite point set `P` and finite line set `L` in `ℝ²`,
`(I - |L| - 4|P|) ^ 3 ≤ 32 * |L| ^ 2 * |P| ^ 2`. -/
public theorem szemerediTrotter_incidences_le_cube (P : Finset (ℝ × ℝ))
    (L : Finset AffineLineR2) :
    ((incidenceCount P L : ℝ) - L.card - 4 * P.card) ^ 3 ≤
      32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
  by_cases hnn : 0 ≤ (incidenceCount P L : ℝ) - L.card - 4 * P.card
  · rcases exists_lineGraph_of_incidence P L with ⟨G, _, D, hedge_lb, hcr_ub⟩
    have hn_eq : Fintype.card ↥P = P.card := Fintype.card_coe P
    have hedge_real : (incidenceCount P L : ℝ) - L.card ≤ G.edgeFinset.card := by
      exact_mod_cast hedge_lb
    have hcr_sq : (D.crossingCount : ℝ) ≤ (L.card : ℝ) ^ 2 / 2 := by
      have hcr_nat : 2 * D.crossingCount ≤ L.card * L.card :=
        hcr_ub.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      have hcr_r : 2 * (D.crossingCount : ℝ) ≤ (L.card : ℝ) * L.card := by exact_mod_cast hcr_nat
      linarith only [hcr_r, show (L.card : ℝ) * L.card = (L.card : ℝ) ^ 2 by ring]
    have h4 : 4 * Fintype.card ↥P ≤ G.edgeFinset.card := by
      rw [hn_eq]
      exact Nat.cast_le (α := ℝ).mp (by cast_linarith only [hnn, hedge_real])
    have hcube : (G.edgeFinset.card : ℝ) ^ 3 ≤ 64 * (P.card : ℝ) ^ 2 * D.crossingCount := by
      have hnat := D.cube_le_sixtyfour_mul_sq_mul_crossingCount h4
      rw [hn_eq] at hnat
      exact_mod_cast hnat
    have hrhs_le : 64 * (P.card : ℝ) ^ 2 * D.crossingCount ≤
        32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcr_sq
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (sq_nonneg (P.card : ℝ)))
      linarith only [hmul,
        show 64 * (P.card : ℝ) ^ 2 * ((L.card : ℝ) ^ 2 / 2) =
          32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2 by ring]
    have hdiff_le : (incidenceCount P L : ℝ) - L.card - 4 * P.card ≤ G.edgeFinset.card := by
      linarith only [hedge_real, Nat.cast_nonneg (α := ℝ) P.card]
    exact (pow_le_pow_left₀ hnn hdiff_le 3).trans (hcube.trans hrhs_le)
  · exact (Odd.pow_nonpos (by decide) (not_le.mp hnn).le).trans
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))

/-- Szemerédi–Trotter point–line incidence theorem ([SzemerediTrotter1983], [Szekely1997]):
`I(P, L) ≤ 32 ^ (1 / 3) * |L| ^ (2 / 3) * |P| ^ (2 / 3) + 4 |P| + |L|`. -/
public theorem szemerediTrotter_incidences_le (P : Finset (ℝ × ℝ))
    (L : Finset AffineLineR2) :
    (incidenceCount P L : ℝ) ≤
      (32 : ℝ) ^ (1 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * P.card + L.card := by
  by_cases hpos : 0 ≤ (incidenceCount P L : ℝ) - L.card - 4 * P.card
  · have hrpow := Real.rpow_le_rpow (pow_nonneg hpos 3)
      (szemerediTrotter_incidences_le_cube P L) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs : (((incidenceCount P L : ℝ) - L.card - 4 * P.card) ^ 3) ^ (1 / 3 : ℝ) =
        (incidenceCount P L : ℝ) - L.card - 4 * P.card := by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hpos (by decide)
    have hrhs : (32 * (L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2) ^ (1 / 3 : ℝ) =
        (32 : ℝ) ^ (1 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) := by
      rw [Real.mul_rpow (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _),
        Real.mul_rpow (by norm_num) (sq_nonneg _),
        ← Real.rpow_natCast (L.card : ℝ) 2, ← Real.rpow_natCast (P.card : ℝ) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    rw [hlhs, hrhs] at hrpow
    linarith only [hrpow]
  · have hterm : 0 ≤
        (32 : ℝ) ^ (1 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith only [not_le.mp hpos, hterm]

/-- Szemerédi–Trotter `k`-rich lines bound (`2 ≤ k`): the number of lines in `L` incident to
at least `k` points of `P` is at most `256 * |P| ^ 2 / (k - 1) ^ 3 + 8 * |P| / (k - 1)`. -/
public theorem richLines_card_le (P : Finset (ℝ × ℝ)) (L : Finset AffineLineR2)
    {k : ℕ} (hk : 2 ≤ k) :
    ((richLines P L k).card : ℝ) ≤
      256 * (P.card : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 + 8 * (P.card : ℝ) / ((k : ℝ) - 1) := by
  classical
  let L' := richLines P L k
  have hinc_real : (k : ℝ) * L'.card ≤ incidenceCount P L' := by
    have hnat : k * L'.card ≤ incidenceCount P L' := by
      rw [incidenceCount_eq_sum_lines]
      have hs := Finset.sum_le_sum fun ℓ hℓ => ((mem_richLines_iff P L k ℓ).mp hℓ).2
      rwa [Finset.sum_const, smul_eq_mul, mul_comm] at hs
    exact_mod_cast hnat
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith only [hk]
  have hn_nn : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  by_cases hm_le : (L'.card : ℝ) ≤ 8 * (P.card : ℝ) / ((k : ℝ) - 1)
  · exact hm_le.trans (le_add_of_nonneg_of_le
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hk1_pos.le 3)) le_rfl)
  · have hm_gt : 8 * (P.card : ℝ) / ((k : ℝ) - 1) < L'.card := not_le.mp hm_le
    have hm_pos : (0 : ℝ) < L'.card :=
      lt_of_le_of_lt (div_nonneg (mul_nonneg (by norm_num) hn_nn) hk1_pos.le) hm_gt
    have hdiff_lb : (((k : ℝ) - 1) / 2) * L'.card ≤
        (incidenceCount P L' : ℝ) - L'.card - 4 * P.card := by
      linarith only [hinc_real, (div_lt_iff₀ hk1_pos).mp hm_gt]
    have hpow := (pow_le_pow_left₀ (mul_nonneg (div_nonneg hk1_pos.le (by norm_num)) hm_pos.le)
      hdiff_lb 3).trans (szemerediTrotter_incidences_le_cube P L')
    have hmul : (L'.card : ℝ) * ((k : ℝ) - 1) ^ 3 * (L'.card : ℝ) ^ 2 ≤
        256 * (P.card : ℝ) ^ 2 * (L'.card : ℝ) ^ 2 := by
      linarith only [hpow,
        show ((((k : ℝ) - 1) / 2) * (L'.card : ℝ)) ^ 3 =
          ((L'.card : ℝ) * ((k : ℝ) - 1) ^ 3 * (L'.card : ℝ) ^ 2) / 8 by ring]
    have hm_bound : (L'.card : ℝ) ≤ 256 * (P.card : ℝ) ^ 2 / ((k : ℝ) - 1) ^ 3 :=
      (le_div_iff₀ (pow_pos hk1_pos 3)).mpr (le_of_mul_le_mul_right hmul (pow_pos hm_pos 2))
    exact hm_bound.trans (le_add_of_le_of_nonneg le_rfl
      (div_nonneg (mul_nonneg (by norm_num) hn_nn) hk1_pos.le))

/-! ### Elekes sum–product lower bound -/

private theorem elekes_poly_contradiction {N₀ u n m I : ℝ}
    (hN₀ : 0 < N₀) (hu : 7 < u) (hn_nn : 0 ≤ n) (hNu : u ^ 2 ≤ (51 / 50 : ℝ) * N₀)
    (hn : n < (9 / 64 : ℝ) * u ^ 5) (hm : m = N₀ * u ^ 2) (hI : N₀ * u ^ 4 ≤ I)
    (hst : (I - m - 4 * n) ^ 3 ≤ 32 * m ^ 2 * n ^ 2) : False := by
  have hu_pos : 0 < u := lt_trans (by norm_num) hu
  have h4n : 4 * n ≤ (459 / 800 : ℝ) * N₀ * u ^ 3 :=
    calc 4 * n ≤ 4 * ((9 / 64 : ℝ) * u ^ 5) := mul_le_mul_of_nonneg_left hn.le (by norm_num)
      _ = (9 / 16 : ℝ) * (u ^ 2 * u ^ 3) := by ring
      _ ≤ (9 / 16 : ℝ) * ((51 / 50 : ℝ) * N₀ * u ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hNu (pow_nonneg hu_pos.le 3)) (by norm_num)
      _ = (459 / 800 : ℝ) * N₀ * u ^ 3 := by ring
  have hdiff_quad : (7 / 8 : ℝ) * u ^ 2 ≤ u ^ 2 - (459 / 800 : ℝ) * u - 1 := by
    have hpos : 0 ≤ (1 / 8 : ℝ) * (u - 7) ^ 2 + (941 / 800 : ℝ) * (u - 7) + 887 / 800 :=
      add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by norm_num) (sub_pos.mpr hu).le)) (by norm_num)
    exact sub_nonneg.mp (hpos.trans_eq (by ring))
  have hdiff_lb : (7 / 8 : ℝ) * N₀ * u ^ 4 ≤ I - m - 4 * n :=
    calc (7 / 8 : ℝ) * N₀ * u ^ 4 = N₀ * u ^ 2 * ((7 / 8 : ℝ) * u ^ 2) := by ring
      _ ≤ N₀ * u ^ 2 * (u ^ 2 - (459 / 800 : ℝ) * u - 1) :=
          mul_le_mul_of_nonneg_left hdiff_quad (mul_nonneg hN₀.le (sq_nonneg u))
      _ = N₀ * u ^ 4 - N₀ * u ^ 2 - (459 / 800 : ℝ) * N₀ * u ^ 3 := by ring
      _ ≤ I - m - 4 * n := sub_le_sub (sub_le_sub hI hm.le) h4n
  have hlhs_pow : (343 / 512 : ℝ) * (N₀ ^ 3 * u ^ 12) ≤ (I - m - 4 * n) ^ 3 :=
    (show (343 / 512 : ℝ) * (N₀ ^ 3 * u ^ 12) = ((7 / 8 : ℝ) * N₀ * u ^ 4) ^ 3 by ring).trans_le
      (pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by norm_num) hN₀.le) (pow_nonneg hu_pos.le 4)) hdiff_lb 3)
  have hrhs1 : 32 * m ^ 2 * n ^ 2 < (81 / 128 : ℝ) * (N₀ ^ 2 * u ^ 12 * u ^ 2) := by
    rw [hm]
    exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn hn_nn (by decide : 2 ≠ 0))
      (mul_pos (by norm_num) (sq_pos_of_pos (mul_pos hN₀ (sq_pos_of_pos hu_pos))))).trans_eq
      (by ring)
  have hrhs2 : (81 / 128 : ℝ) * (N₀ ^ 2 * u ^ 12 * u ^ 2) ≤
      (4131 / 6400 : ℝ) * (N₀ ^ 3 * u ^ 12) :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hNu (mul_nonneg (sq_nonneg N₀) (pow_nonneg hu_pos.le 12)))
      (by norm_num : (0 : ℝ) ≤ 81 / 128)).trans_eq (by ring)
  exact lt_irrefl _ (hlhs_pow.trans_lt (hst.trans_lt (lt_trans (hrhs1.trans_le hrhs2)
    (mul_lt_mul_of_pos_right (by norm_num) (mul_pos (pow_pos hN₀ 3) (pow_pos hu_pos 12))))))

/-- Elekes's sum–product theorem ([Elekes1997]): for every finite set `A : Finset ℝ`,
`(3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ≤ max (A + A).card (A * A).card`. -/
public theorem elekes_sum_product_ge (A : Finset ℝ) :
    (3 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 4 : ℝ) ≤ max (A + A).card (A * A).card := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  classical
  let N := A.card
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨a₀, ha₀⟩)
  let M : ℝ := ((max (A + A).card (A * A).card : ℕ) : ℝ)
  have hadd_le_M : ((A + A).card : ℝ) ≤ M := Nat.cast_le.mpr (le_max_left _ _)
  have hmul_le_M : ((A * A).card : ℝ) ≤ M := Nat.cast_le.mpr (le_max_right _ _)
  have hN_le_M : (N : ℝ) ≤ M := (Nat.cast_le.mpr
    ((Finset.card_image_of_injective A (add_right_injective a₀)).symm.trans_le
      (Finset.card_le_card fun _ hy => (Finset.mem_image.mp hy).elim fun _ ⟨hx, h⟩ =>
        h ▸ Finset.add_mem_add ha₀ hx))).trans hadd_le_M
  let t : ℝ := (N : ℝ) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hN_rpos _
  have ht4 : t ^ 4 = N := by
    dsimp only [t]
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow hN_rpos.le (by decide)
  have ht5 : t ^ 5 = (N : ℝ) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_natCast t 5, ← Real.rpow_mul hN_rpos.le]
    norm_num
  by_cases hN50 : N ≤ 50
  · have ht4_le : t ^ 4 ≤ (8 / 3 : ℝ) ^ 4 :=
      ht4.symm ▸ (Nat.cast_le.mpr hN50).trans (by norm_num)
    have ht_le : t ≤ 8 / 3 := le_of_pow_le_pow_left₀ (by decide) (by norm_num) ht4_le
    rw [← ht5, show t ^ 5 = t * t ^ 4 by ring, ht4]
    nlinarith only [ht_le, hN_le_M, hN_rpos]
  · have hN51 : 51 ≤ N := by omega
    by_contra hlt
    have hM_lt : M < (3 / 8 : ℝ) * t ^ 5 := ht5.symm ▸ by exact_mod_cast (not_le.mp hlt)
    let A₀ := A.erase 0
    have hA₀_ge : N - 1 ≤ A₀.card := Finset.pred_card_le_card_erase
    let P : Finset (ℝ × ℝ) := (A + A) ×ˢ (A * A)
    let lineFn (p : ℝ × ℝ) : AffineLineR2 := AffineLineR2.nonvert p.1 (-(p.1 * p.2))
    let L : Finset AffineLineR2 := (A₀ ×ˢ A).image lineFn
    have hline_inj : Set.InjOn lineFn ↑(A₀ ×ˢ A) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ _ heq
      rcases AffineLineR2.nonvert.injEq .. |>.mp heq with ⟨rfl, hb⟩
      exact Prod.ext rfl (mul_left_cancel₀
        (Finset.mem_erase.mp (Finset.mem_product.mp h1).1).1 (neg_inj.mp hb))
    let Φ : ℝ × ℝ × ℝ → (ℝ × ℝ) × AffineLineR2
      | (a, b, c) => ((b + c, a * c), lineFn (a, b))
    have hinc_lb : A₀.card * (N * N) ≤ incidenceCount P L := by
      rw [← Finset.card_product (s := A) (t := A), ← Finset.card_product (s := A₀)]
      refine Finset.card_le_card_of_injOn Φ (fun ⟨a, b, c⟩ hx => ?_)
        (fun ⟨a₁, b₁, c₁⟩ h1 ⟨a₂, b₂, c₂⟩ h2 heq => ?_)
      · rcases Finset.mem_product.mp hx with ⟨ha, hbc⟩
        rcases Finset.mem_product.mp hbc with ⟨hb, hc⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.add_mem_add hb hc,
            Finset.mul_mem_mul (Finset.erase_subset 0 A ha) hc⟩,
           Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩⟩, ?_⟩)
        simp only [Φ, lineFn, AffineLineR2.contains_nonvert_iff]
        ring
      · rcases Prod.ext_iff.mp heq with ⟨hp, hline⟩
        rcases Prod.ext_iff.mp (hline_inj
          (Finset.mem_product.mpr ⟨(Finset.mem_product.mp h1).1,
            (Finset.mem_product.mp (Finset.mem_product.mp h1).2).1⟩)
          (Finset.mem_product.mpr ⟨(Finset.mem_product.mp h2).1,
            (Finset.mem_product.mp (Finset.mem_product.mp h2).2).1⟩) hline) with ⟨rfl, rfl⟩
        exact Prod.ext rfl (Prod.ext rfl (add_left_cancel (Prod.ext_iff.mp hp).1))
    have hu2 : (t ^ 2) ^ 2 = N := (show (t ^ 2) ^ 2 = t ^ 4 by ring).trans ht4
    have hu_gt7 : 7 < t ^ 2 := by
      nlinarith only [hu2, sq_pos_of_pos ht_pos,
        show (7 : ℝ) ^ 2 < (N : ℝ) by cast_linarith only [hN51]]
    have hNu : (t ^ 2) ^ 2 ≤ (51 / 50 : ℝ) * (A₀.card : ℝ) := by
      have h50 : 50 * N ≤ 51 * A₀.card := by omega
      rw [hu2]
      cast_linarith only [h50]
    have hn_lt : (P.card : ℝ) < (9 / 64 : ℝ) * (t ^ 2) ^ 5 := by
      have hn_le : (P.card : ℝ) ≤ M ^ 2 := by
        rw [Finset.card_product, Nat.cast_mul, sq]
        exact mul_le_mul hadd_le_M hmul_le_M (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hM2_lt := pow_lt_pow_left₀ hM_lt (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
      rw [show ((3 / 8 : ℝ) * t ^ 5) ^ 2 = (9 / 64 : ℝ) * (t ^ 2) ^ 5 by ring] at hM2_lt
      exact hn_le.trans_lt hM2_lt
    have hI_ge : (A₀.card : ℝ) * (t ^ 2) ^ 4 ≤ incidenceCount P L := by
      rw [show (t ^ 2) ^ 4 = (t ^ 2) ^ 2 * (t ^ 2) ^ 2 by ring, hu2]
      exact_mod_cast hinc_lb
    exact elekes_poly_contradiction (Nat.cast_pos.mpr (by omega)) hu_gt7 (Nat.cast_nonneg _) hNu
      hn_lt (by rw [Finset.card_image_of_injOn hline_inj, Finset.card_product, Nat.cast_mul, hu2])
      hI_ge (szemerediTrotter_incidences_le_cube P L)

end Cslib.Incidence
