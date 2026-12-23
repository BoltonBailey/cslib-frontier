/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Combinatorics.Design.PG2AndReiman
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.CrossingNumber
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.PlaneSegment
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Szemerédi–Trotter Incidence Bound, Beck's Theorem, Reiman's Bound, and Elekes Witnesses

Defines affine lines in `ℝ²` (`AffineLineR2`), field-polymorphic affine lines (`AffineLine2`),
point–line incidence counts (`incidenceCount`, `incidenceCount2`), and `k`-rich line sets
(`richLines`), then proves:

1. **Szemerédi–Trotter incidence bound and `k`-rich lines** via Székely's crossing-number argument
   (`CrossingNumber`), together with **Elekes's unconditional `Ω(|A|^(5/4))` sum–product bound**
   ([SzemerediTrotter1983]; [Szekely1997]; [Elekes1997]).
2. **Quantitative threshold-free Beck Two-Extremes Theorem in `ℝ²`** (`beck_two_extremes_r2`,
   [Beck1983]), derived directly from `richLines_card_le` via exact Abel summation and telescoping.
3. **Elekes rich-lattice tightness witnesses** (`elekesRectPoints`, `elekesRectLines`,
   `elekesLatticePoints`, `elekesLatticeLines`, `elekesRect_incidenceCount`,
   `elekesLattice_incidenceCount_eq`), certifying exact `Θ(|P|^(2/3) |L|^(2/3))` tightness.
4. **All-field Reiman `K_{2,2}` incidence bound and `AG(2, 47)` finite-field barrier**
   (`reiman_pointLine_all_fields`, `ag2Points`, `ag2Lines`, `ag2_reiman_eq`,
   `ag2_violates_real_szemerediTrotter_at_47`; [Reiman1958]), deduced from
   `Cslib.Combinatorics.Design.reiman_sq_card_inc_le` and certifying that real Euclidean order is
   strictly necessary for exponent `4 / 3`.

## Main definitions

* `Cslib.Incidence.AffineLineR2`: non-vertical (`y = m * x + c`) or vertical (`x = x₀`) affine
  line in `ℝ²`.
* `Cslib.Incidence.AffineLineR2.Contains`: incidence predicate for a point on an affine line.
* `Cslib.Incidence.AffineLine2`, `Cslib.Incidence.AffineLine2.Contains`,
  `Cslib.Incidence.affineLineR2Equiv`: field-polymorphic planar affine lines and equivalence with
  `AffineLineR2`.
* `Cslib.Incidence.incidenceCount`, `Cslib.Incidence.incidenceCount2`: point–line incidence counts
  in `ℝ²` and over arbitrary fields `K`.
* `Cslib.Incidence.richLines`: lines in `L` incident to at least `k` points of `P`.
* `Cslib.Incidence.lineThrough`, `Cslib.Incidence.connectingLines`,
  `Cslib.Incidence.maxCollinear`: connecting lines and maximum collinearity in `ℝ²`.
* `Cslib.Incidence.elekesRectPoints`, `Cslib.Incidence.elekesRectLines`,
  `Cslib.Incidence.elekesLatticePoints`, `Cslib.Incidence.elekesLatticeLines`: Elekes rich-lattice
  families.
* `Cslib.Incidence.ag2Points`, `Cslib.Incidence.ag2Lines`: point and line sets of the finite
  affine plane `AG(2, K)`.

## Main results

* `Cslib.Incidence.affineLine2_eq_of_contains_two` and
  `Cslib.Incidence.affineLineR2_eq_of_contains_two`: two distinct points determine at most one
  planar affine line.
* `Cslib.Incidence.szemerediTrotter_incidences_le_cube`: exact polynomial form
  `(I - |L| - 4|P|) ^ 3 ≤ 32 * |L| ^ 2 * |P| ^ 2`.
* `Cslib.Incidence.szemerediTrotter_incidences_le`:
  `I(P, L) ≤ 32 ^ (1/3) * |L| ^ (2/3) * |P| ^ (2/3) + 4|P| + |L|`.
* `Cslib.Incidence.richLines_card_le`: `m_k ≤ 256 |P|^2 / (k - 1)^3 + 8 |P| / (k - 1)` for `2 ≤ k`.
* `Cslib.Incidence.elekes_sum_product_ge`:
  `(3 / 8) * |A| ^ (5 / 4) ≤ max |A + A| |A * A|` for every finite `A : Finset ℝ`.
* `Cslib.Incidence.beck_two_extremes_r2`: quantitative threshold-free Beck Two-Extremes Theorem.
* `Cslib.Incidence.elekesRect_incidenceCount` and `Cslib.Incidence.elekesLattice_incidenceCount_eq`:
  exact `Θ(|P|^(2/3) |L|^(2/3))` Szemerédi–Trotter tightness on rectangular and square lattices.
* `Cslib.Incidence.reiman_pointLine_all_fields`, `Cslib.Incidence.ag2_reiman_eq`, and
  `Cslib.Incidence.ag2_violates_real_szemerediTrotter_at_47`: all-field Reiman bound and `AG(2, 47)`
  real-vs-finite-field separation.

## Implementation notes

* Given `(P, L)`, each line `ℓ ∈ L` contributes consecutive segments between its points sorted by
  a 1D line coordinate (`x` for non-vertical lines, `y` for vertical lines), producing a
  straight-line drawing with at least `I(P, L) - |L|` edges and at most `|L| (|L| - 1) / 2`
  crossings.
* `affineLineR2_eq_of_contains_two` delegates to the field-polymorphic
  `affineLine2_eq_of_contains_two` via `affineLineR2Equiv`, and `reiman_pointLine_all_fields`
  delegates to `Cslib.Combinatorics.Design.reiman_sq_card_inc_le`.

## References

* [J. Beck, *On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in
  combinatorial geometry*][Beck1983].
* [G. Elekes, *On the number of sums and products*][Elekes1997].
* [I. Reiman, *Über ein Problem von K. Zarankiewicz*][Reiman1958].
* [L. A. Székely, *Crossing numbers and hard Erdős problems in discrete
  geometry*][Szekely1997].
* [E. Szemerédi and W. T. Trotter, *Extremal problems in discrete
  geometry*][SzemerediTrotter1983].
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

/-- Affine line in `K × K` over any field `K`: non-vertical `y = slope * x + intercept` or
vertical `x = xCoord`. -/
public inductive AffineLine2 (K : Type*) : Type _
  /-- Non-vertical line `y = slope * x + intercept`. -/
  | nonvert (slope intercept : K)
  /-- Vertical line `x = xCoord`. -/
  | vert (xCoord : K)
  deriving DecidableEq

section AffineLine2Basic

variable {K : Type*}

/-- Point–line incidence predicate over any field `K`. -/
@[expose] public def AffineLine2.Contains [Ring K] (ℓ : AffineLine2 K) (p : K × K) : Prop :=
  match ℓ with
  | .nonvert m c => p.snd = m * p.fst + c
  | .vert x₀ => p.fst = x₀

/-- Decidability of `AffineLine2.Contains` when `K` has decidable equality. -/
public instance AffineLine2.instDecidableContains [Ring K] [DecidableEq K]
    (ℓ : AffineLine2 K) (p : K × K) : Decidable (ℓ.Contains p) := by
  cases ℓ with
  | nonvert m c => exact inferInstanceAs (Decidable (p.snd = m * p.fst + c))
  | vert x₀ => exact inferInstanceAs (Decidable (p.fst = x₀))

@[simp]
public theorem AffineLine2.contains_nonvert_iff [Ring K] (m c : K) (p : K × K) :
    (AffineLine2.nonvert m c).Contains p ↔ p.2 = m * p.1 + c :=
  Iff.rfl

@[simp]
public theorem AffineLine2.contains_vert_iff [Ring K] (x₀ : K) (p : K × K) :
    (AffineLine2.vert x₀).Contains p ↔ p.1 = x₀ :=
  Iff.rfl

/-- Over every field `K`, two distinct points determine at most one `AffineLine2 K`. -/
public theorem affineLine2_eq_of_contains_two [Field K] {ℓ₁ ℓ₂ : AffineLine2 K}
    {p q : K × K} (hpq : p ≠ q)
    (h1p : ℓ₁.Contains p) (h1q : ℓ₁.Contains q)
    (h2p : ℓ₂.Contains p) (h2q : ℓ₂.Contains q) : ℓ₁ = ℓ₂ := by
  cases ℓ₁ with
  | nonvert m₁ c₁ =>
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      simp only [AffineLine2.contains_nonvert_iff] at h1p h1q h2p h2q
      have hne : p.1 ≠ q.1 := fun hx => hpq (Prod.ext hx (by rw [h1p, h1q, hx]))
      have hsub : (m₁ - m₂) * (p.1 - q.1) = 0 := by
        rw [show (m₁ - m₂) * (p.1 - q.1) =
            (m₁ * p.1 + c₁ - (m₂ * p.1 + c₂)) - (m₁ * q.1 + c₁ - (m₂ * q.1 + c₂)) by ring,
          h1p.symm.trans h2p, h1q.symm.trans h2q, sub_self, sub_self, sub_self]
      have hm : m₁ = m₂ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hne))
      rw [hm] at h1p ⊢
      exact congrArg (AffineLine2.nonvert m₂) (add_left_cancel (h1p.symm.trans h2p))
    | vert x₂ =>
      exact absurd (Prod.ext (h2p.trans h2q.symm) (by rw [h1p, h1q, h2p, h2q])) hpq
  | vert x₁ =>
    cases ℓ₂ with
    | nonvert m₂ c₂ =>
      exact absurd (Prod.ext (h1p.trans h1q.symm) (by rw [h2p, h2q, h1p, h1q])) hpq
    | vert x₂ =>
      exact congrArg AffineLine2.vert (h1p.symm.trans h2p)

end AffineLine2Basic

/-- Equivalence between `AffineLineR2` and `AffineLine2 ℝ`. -/
@[expose] public def affineLineR2Equiv : AffineLineR2 ≃ AffineLine2 ℝ where
  toFun
    | .nonvert m c => .nonvert m c
    | .vert x₀ => .vert x₀
  invFun
    | .nonvert m c => .nonvert m c
    | .vert x₀ => .vert x₀
  left_inv := by rintro (⟨m, c⟩ | x₀) <;> rfl
  right_inv := by rintro (⟨m, c⟩ | x₀) <;> rfl

/-- `affineLineR2Equiv` preserves point–line incidence. -/
public theorem affineLineR2Equiv_contains_iff (ℓ : AffineLineR2) (p : ℝ × ℝ) :
    (affineLineR2Equiv ℓ).Contains p ↔ ℓ.Contains p := by
  cases ℓ <;> rfl

/-- Two distinct points in `ℝ²` determine a unique `AffineLineR2`. -/
public theorem affineLineR2_eq_of_contains_two {ℓ₁ ℓ₂ : AffineLineR2} {p q : ℝ × ℝ} (hpq : p ≠ q)
    (h1p : ℓ₁.Contains p) (h1q : ℓ₁.Contains q)
    (h2p : ℓ₂.Contains p) (h2q : ℓ₂.Contains q) : ℓ₁ = ℓ₂ :=
  affineLineR2Equiv.injective <| affineLine2_eq_of_contains_two hpq
    ((affineLineR2Equiv_contains_iff ..).mpr h1p) ((affineLineR2Equiv_contains_iff ..).mpr h1q)
    ((affineLineR2Equiv_contains_iff ..).mpr h2p) ((affineLineR2Equiv_contains_iff ..).mpr h2q)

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
    have hA₀_ge : N - 1 ≤ A₀.card := Finset.card_sub_one_le_card_erase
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

/-! ### Beck's Two-Extremes Theorem in `ℝ²` -/

/-- The affine line in `ℝ²` passing through points `p` and `q` (vertical when `p.fst = q.fst`). -/
@[expose] public noncomputable def lineThrough (p q : ℝ × ℝ) : AffineLineR2 :=
  open scoped Classical in
  if p.fst = q.fst then AffineLineR2.vert p.fst
  else
    let m := (q.snd - p.snd) / (q.fst - p.fst)
    AffineLineR2.nonvert m (p.snd - m * p.fst)

/-- `lineThrough p q` contains `p`. -/
public theorem lineThrough_contains_left (p q : ℝ × ℝ) : (lineThrough p q).Contains p := by
  classical
  unfold lineThrough
  split_ifs with hx
  · rfl
  · rw [AffineLineR2.contains_nonvert_iff]
    ring

/-- `lineThrough p q` contains `q`. -/
public theorem lineThrough_contains_right (p q : ℝ × ℝ) : (lineThrough p q).Contains q := by
  classical
  unfold lineThrough
  split_ifs with hx
  · exact hx.symm
  · rw [AffineLineR2.contains_nonvert_iff]
    have hne : q.fst - p.fst ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    field_simp [hne]
    ring

/-- The finite set of affine lines determined by pairs of distinct points in `P`. -/
@[expose] public noncomputable def connectingLines (P : Finset (ℝ × ℝ)) : Finset AffineLineR2 :=
  open scoped Classical in
  P.offDiag.image fun pq => lineThrough pq.fst pq.snd

/-- Membership characterization of `connectingLines`. -/
public theorem mem_connectingLines_iff {P : Finset (ℝ × ℝ)} {ℓ : AffineLineR2} :
    ℓ ∈ connectingLines P ↔
      ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ ℓ.Contains p ∧ ℓ.Contains q := by
  classical
  simp only [connectingLines, Finset.mem_image, Finset.mem_offDiag]
  refine ⟨fun ⟨⟨p, q⟩, ⟨hp, hq, hne⟩, h⟩ =>
      ⟨p, hp, q, hq, hne, h ▸ lineThrough_contains_left p q, h ▸ lineThrough_contains_right p q⟩,
    fun ⟨p, hp, q, hq, hne, hlp, hlq⟩ => ⟨(p, q), ⟨hp, hq, hne⟩,
      affineLineR2_eq_of_contains_two hne
        (lineThrough_contains_left p q) (lineThrough_contains_right p q) hlp hlq⟩⟩

/-- Maximum number of points of `P` lying on any single line of `connectingLines P`. -/
@[expose] public noncomputable def maxCollinear (P : Finset (ℝ × ℝ)) : ℕ :=
  open scoped Classical in
  (connectingLines P).sup fun ℓ => (P.filter fun p => ℓ.Contains p).card

/-- Every line in `connectingLines P` contains at most `maxCollinear P` points of `P`. -/
public theorem card_filter_le_maxCollinear {P : Finset (ℝ × ℝ)} {ℓ : AffineLineR2}
    [DecidablePred ℓ.Contains] (hℓ : ℓ ∈ connectingLines P) :
    (P.filter fun p => ℓ.Contains p).card ≤ maxCollinear P := by
  classical
  unfold maxCollinear
  convert Finset.le_sup (f := fun ℓ' : AffineLineR2 => (P.filter fun p => ℓ'.Contains p).card) hℓ

/-- If `2 ≤ P.card`, then `connectingLines P` is nonempty and `2 ≤ maxCollinear P`. -/
public theorem two_le_maxCollinear_of_two_le_card {P : Finset (ℝ × ℝ)} (hP : 2 ≤ P.card) :
    2 ≤ maxCollinear P := by
  classical
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hℓ : lineThrough p q ∈ connectingLines P :=
    mem_connectingLines_iff.mpr
      ⟨p, hp, q, hq, hpq, lineThrough_contains_left p q, lineThrough_contains_right p q⟩
  have hsub : ({p, q} : Finset (ℝ × ℝ)) ⊆ P.filter fun r => (lineThrough p q).Contains r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with hrp | hr'
    · exact hrp.symm ▸ Finset.mem_filter.mpr ⟨hp, lineThrough_contains_left p q⟩
    · exact (Finset.mem_singleton.mp hr').symm ▸
        Finset.mem_filter.mpr ⟨hq, lineThrough_contains_right p q⟩
  exact ((Finset.card_pair hpq).symm.trans_le (Finset.card_le_card hsub)).trans
    (card_filter_le_maxCollinear hℓ)

/-- Ordered-pair double counting over `connectingLines P`:
`|P| * (|P| - 1) = ∑ ℓ ∈ connectingLines P, r_ℓ * (r_ℓ - 1)`. -/
private theorem card_offDiag_eq_sum_connectingLines (P : Finset (ℝ × ℝ)) :
    P.card * (P.card - 1) =
      open scoped Classical in
      ∑ ℓ ∈ connectingLines P,
        (P.filter fun p => ℓ.Contains p).card *
          ((P.filter fun p => ℓ.Contains p).card - 1) := by
  classical
  rw [Nat.mul_sub_one, ← Finset.offDiag_card,
    Finset.card_eq_sum_card_fiberwise (f := fun pq : (ℝ × ℝ) × (ℝ × ℝ) => lineThrough pq.1 pq.2)
      (t := connectingLines P) fun pq hpq => Finset.mem_image.mpr ⟨pq, hpq, rfl⟩]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Nat.mul_sub_one, ← Finset.offDiag_card]
  congr 1
  ext ⟨p, q⟩
  simp only [Finset.mem_filter, Finset.mem_offDiag]
  exact ⟨fun ⟨⟨hp, hq, hne⟩, h⟩ =>
      ⟨⟨hp, h ▸ lineThrough_contains_left p q⟩, ⟨hq, h ▸ lineThrough_contains_right p q⟩, hne⟩,
    fun ⟨⟨hp, hlp⟩, ⟨hq, hlq⟩, hne⟩ => ⟨⟨hp, hq, hne⟩, affineLineR2_eq_of_contains_two hne
      (lineThrough_contains_left p q) (lineThrough_contains_right p q) hlp hlq⟩⟩

/-- Exact Abel summation bound on `r * (r - 1)` above threshold `T` up to `K`. -/
private theorem mul_pred_le_abel_sum (T K r : ℕ) (hrK : r ≤ K) :
    r * (r - 1) ≤ T * (T - 1) +
      ∑ k ∈ Finset.Icc (T + 1) K, if k ≤ r then 2 * (k - 1) else 0 := by
  by_cases hrT : r ≤ T
  · exact (Nat.mul_le_mul hrT (Nat.sub_le_sub_right hrT 1)).trans (Nat.le_add_right _ _)
  · have hsum_eq : ∑ k ∈ Finset.Icc (T + 1) K, (if k ≤ r then 2 * (k - 1) else 0) =
        ∑ k ∈ Finset.Icc (T + 1) r, 2 * (k - 1) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun k => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsum_eq]
    suffices ∀ m, T ≤ m → m * (m - 1) = T * (T - 1) + ∑ k ∈ Finset.Icc (T + 1) m, 2 * (k - 1) from
      (this r (by omega)).le
    intro m hTm
    induction m, hTm using Nat.le_induction with
    | base => simp
    | succ j hTj ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← Nat.add_assoc, ← ih, Nat.add_sub_cancel]
      rcases j with _ | t
      · simp
      · simp only [Nat.add_sub_cancel]
        ring

/-- Elementary telescoping sum bound:
`∑ k ∈ Icc (T + 1) K, 1 / (k - 1)^2 ≤ 1 / (T - 1)` for `2 ≤ T`. -/
private theorem sum_inv_sq_Icc_le (T K : ℕ) (hT : 2 ≤ T) :
    ∑ k ∈ Finset.Icc (T + 1) K, (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((T : ℝ) - 1) := by
  have hT1 : (0 : ℝ) < (T : ℝ) - 1 := by cast_linarith only [hT]
  by_cases hTK : K < T + 1
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have htele : ∀ m, T ≤ m →
        ∑ k ∈ Finset.Icc (T + 1) m, (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) =
          1 / ((T : ℝ) - 1) - 1 / ((m : ℝ) - 1) := by
      intro m hTm
      induction m, hTm using Nat.le_induction with
      | base => simp
      | succ j hTj ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih]
        push_cast
        ring
    have hstep : ∀ k ∈ Finset.Icc (T + 1) K,
        (1 : ℝ) / ((k : ℝ) - 1) ^ 2 ≤ 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) := by
      intro k hk
      have hklo : T + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have ha : (0 : ℝ) < (k : ℝ) - 2 := by cast_linarith only [hT, hklo]
      have hb : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hdiff : 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) =
          1 / (((k : ℝ) - 2) * ((k : ℝ) - 1)) := by
        field_simp [ha.ne', hb.ne']
        ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by cast_linarith only [hT, hTK]
    calc _ ≤ ∑ k ∈ Finset.Icc (T + 1) K, (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) :=
          Finset.sum_le_sum hstep
      _ = 1 / ((T : ℝ) - 1) - 1 / ((K : ℝ) - 1) := htele K (by omega)
      _ ≤ 1 / ((T : ℝ) - 1) := sub_le_self _ (by positivity)

/-- **Quantitative Threshold-Free Beck Two-Extremes Theorem in `ℝ²`** ([Beck1983]):
for every finite point set `P : Finset (ℝ × ℝ)` with `2 ≤ P.card`, either at least `|P| / 48`
points are collinear, or `P` determines at least `|P|^2 / 9443328` distinct connecting lines.
Proved directly from `Cslib.Incidence.richLines_card_le` via exact Abel summation and
telescoping (zero dyadic rounding loss, no large-`n₀` threshold). -/
public theorem beck_two_extremes_r2 (P : Finset (ℝ × ℝ)) (hP : 2 ≤ P.card) :
    P.card ≤ 48 * maxCollinear P ∨ P.card ^ 2 ≤ 9443328 * (connectingLines P).card := by
  classical
  by_cases hcol : P.card ≤ 48 * maxCollinear P
  · exact Or.inl hcol
  · right
    set L := connectingLines P
    set K := maxCollinear P
    set n := P.card
    let T : ℕ := 1537
    have hK_ge2 : 2 ≤ K := two_le_maxCollinear_of_two_le_card hP
    have h48K_lt : 48 * K < n := Nat.lt_of_not_ge hcol
    -- Phase 1: Abel summation on ordered pairs across `connectingLines P`
    have hpair_nat : n * (n - 1) ≤
        T * (T - 1) * L.card +
          ∑ k ∈ Finset.Icc (T + 1) K, 2 * (k - 1) * (richLines P L k).card := by
      rw [card_offDiag_eq_sum_connectingLines P]
      calc _ ≤ ∑ ℓ ∈ L, (T * (T - 1) +
              ∑ k ∈ Finset.Icc (T + 1) K,
                if k ≤ (P.filter fun p => ℓ.Contains p).card then 2 * (k - 1) else 0) :=
            Finset.sum_le_sum fun ℓ hℓ =>
              mul_pred_le_abel_sum T K _ (card_filter_le_maxCollinear hℓ)
        _ = T * (T - 1) * L.card +
              ∑ k ∈ Finset.Icc (T + 1) K,
                ∑ ℓ ∈ L, if k ≤ (P.filter fun p => ℓ.Contains p).card then 2 * (k - 1) else 0 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm L.card,
              Finset.sum_comm]
        _ = _ := by
            refine congrArg (T * (T - 1) * L.card + ·) (Finset.sum_congr rfl fun k _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            refine congrArg (2 * (k - 1) * ·) (congrArg Finset.card ?_)
            ext ℓ
            rw [Finset.mem_filter, mem_richLines_iff]
    have hpair_real : (n : ℝ) * ((n : ℝ) - 1) ≤
        2360832 * (L.card : ℝ) +
          ∑ k ∈ Finset.Icc (T + 1) K, 2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) := by
      have hcast : ((n * (n - 1) : ℕ) : ℝ) ≤
          ((T * (T - 1) * L.card +
            ∑ k ∈ Finset.Icc (T + 1) K, 2 * (k - 1) * (richLines P L k).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr hpair_nat
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_add, Nat.cast_mul,
        Nat.cast_sum, show ((T * (T - 1) : ℕ) : ℝ) = 2360832 by norm_num [T]] at hcast
      refine hcast.trans_eq (congrArg (2360832 * (L.card : ℝ) + ·)
        (Finset.sum_congr rfl fun k hk => ?_))
      have hklo : T + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_ofNat, Nat.cast_one]
    -- Phase 2: Bound the high-richness tail via `richLines_card_le` and telescoping
    have hterm : ∀ k ∈ Finset.Icc (T + 1) K,
        2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) ≤
          512 * (n : ℝ) ^ 2 * (1 / ((k : ℝ) - 1) ^ 2) + 16 * (n : ℝ) := by
      intro k hk
      have hklo : T + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith only [hk2]
      refine (mul_le_mul_of_nonneg_left (richLines_card_le P L hk2) (by linarith)).trans_eq ?_
      field_simp [hk1_pos.ne']
      ring
    have hcard_r : ((Finset.Icc (T + 1) K).card : ℝ) ≤ (K : ℝ) := by
      have hcard_nat : (Finset.Icc (T + 1) K).card ≤ K := by
        rw [Nat.card_Icc]
        omega
      exact_mod_cast hcard_nat
    have hsum_rich : ∑ k ∈ Finset.Icc (T + 1) K,
        2 * ((k : ℝ) - 1) * ((richLines P L k).card : ℝ) ≤
          (1 / 3 : ℝ) * (n : ℝ) ^ 2 + 16 * (n : ℝ) * (K : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.Icc (T + 1) K,
              (512 * (n : ℝ) ^ 2 * (1 / ((k : ℝ) - 1) ^ 2) + 16 * (n : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 512 * (n : ℝ) ^ 2 * (∑ k ∈ Finset.Icc (T + 1) K, (1 : ℝ) / ((k : ℝ) - 1) ^ 2) +
              ((Finset.Icc (T + 1) K).card : ℝ) * (16 * (n : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ 512 * (n : ℝ) ^ 2 * (1 / ((T : ℝ) - 1)) + (K : ℝ) * (16 * (n : ℝ)) := by
            gcongr
            exact sum_inv_sq_Icc_le T K (by decide)
        _ = (1 / 3 : ℝ) * (n : ℝ) ^ 2 + 16 * (n : ℝ) * (K : ℝ) := by
            norm_num [T]
            ring
    -- Phase 3: Absorb the tail into `(2 / 3) * n^2` and solve for `|L|`
    have hK_real : (48 : ℝ) * (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast h48K_lt.le
    have hn12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 12 ≤ n by omega)
    have hfinal : (n : ℝ) ^ 2 ≤ 9443328 * (L.card : ℝ) := by
      nlinarith only [hpair_real, hsum_rich, hK_real, hn12, Nat.cast_nonneg (α := ℝ) n]
    exact_mod_cast hfinal

/-! ### Elekes rich-lattice tightness witnesses -/

/-- Rectangular integer lattice `[0, a) × [0, 2ab)` embedded in `ℝ²` (`2 * a ^ 2 * b` points). -/
@[expose] public noncomputable def elekesRectPoints (a b : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range a ×ˢ Finset.range (2 * a * b)).image fun xy => ((xy.fst : ℝ), (xy.snd : ℝ))

/-- Rich integer lines `{y = u * x + v : 0 ≤ u < b, 0 ≤ v < a * b}` (`a * b ^ 2` lines). -/
@[expose] public noncomputable def elekesRectLines (a b : ℕ) : Finset AffineLineR2 :=
  open scoped Classical in
  (Finset.range b ×ˢ Finset.range (a * b)).image fun uv =>
    AffineLineR2.nonvert (uv.fst : ℝ) (uv.snd : ℝ)

/-- Cardinality of `elekesRectPoints a b` is `2 * a ^ 2 * b`. -/
public theorem card_elekesRectPoints (a b : ℕ) : (elekesRectPoints a b).card = 2 * a ^ 2 * b := by
  rw [elekesRectPoints, Finset.card_image_of_injective _ (fun _ _ h =>
      Prod.ext (Nat.cast_injective (Prod.ext_iff.mp h).1)
        (Nat.cast_injective (Prod.ext_iff.mp h).2)),
    Finset.card_product, Finset.card_range, Finset.card_range]
  ring

/-- Cardinality of `elekesRectLines a b` is `a * b ^ 2`. -/
public theorem card_elekesRectLines (a b : ℕ) : (elekesRectLines a b).card = a * b ^ 2 := by
  classical
  rw [elekesRectLines, Finset.card_image_of_injective _ (fun _ _ h => by
      simp only [AffineLineR2.nonvert.injEq] at h
      exact Prod.ext (Nat.cast_injective h.1) (Nat.cast_injective h.2)),
    Finset.card_product, Finset.card_range, Finset.card_range]
  ring

/-- Every line in `elekesRectLines a b` contains exactly `a` points of `elekesRectPoints a b`. -/
public theorem elekesRect_line_card (a b : ℕ) {ℓ : AffineLineR2} (hℓ : ℓ ∈ elekesRectLines a b)
    [DecidablePred ℓ.Contains] :
    ((elekesRectPoints a b).filter fun p => ℓ.Contains p).card = a := by
  classical
  rcases Finset.mem_image.mp hℓ with ⟨⟨u, v⟩, huv, rfl⟩
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  rw [Finset.mem_range] at hu hv
  have heq : (elekesRectPoints a b).filter
      (fun p => (AffineLineR2.nonvert (u : ℝ) (v : ℝ)).Contains p) =
      (Finset.range a).image fun x : ℕ => ((x : ℝ), ((u * x + v : ℕ) : ℝ)) := by
    ext ⟨px, py⟩
    simp only [Finset.mem_filter, AffineLineR2.contains_nonvert_iff, elekesRectPoints,
      Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨x, y⟩, ⟨hx, _⟩, hxy⟩, hline⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      exact ⟨x, hx, Prod.ext rfl (by cast_linarith only [hline])⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      refine ⟨⟨(x, u * x + v), ⟨hx, ?_⟩, rfl⟩, ?_⟩
      · have hux : u * x < b * a := Nat.mul_lt_mul'' hu hx
        nlinarith
      · push_cast
        ring
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Nat.cast_injective (Prod.ext_iff.mp h).1),
    Finset.card_range]

/-- Total incidence count of the rectangular Elekes lattice is `a ^ 2 * b ^ 2`. -/
public theorem elekesRect_incidenceCount (a b : ℕ) :
    incidenceCount (elekesRectPoints a b) (elekesRectLines a b) = a ^ 2 * b ^ 2 := by
  classical
  rw [incidenceCount_eq_sum_lines, Finset.sum_congr rfl fun _ hℓ => elekesRect_line_card a b hℓ,
    Finset.sum_const, smul_eq_mul, card_elekesRectLines]
  ring

/-- Square Elekes integer lattice points `[0, k) × [0, 2k²)` (`2 * k ^ 3` points). -/
@[expose] public noncomputable def elekesLatticePoints (k : ℕ) : Finset (ℝ × ℝ) :=
  elekesRectPoints k k

/-- Square Elekes rich lines `{y = a * x + b : 0 ≤ a < k, 0 ≤ b < k²}` (`k ^ 3` lines). -/
@[expose] public noncomputable def elekesLatticeLines (k : ℕ) : Finset AffineLineR2 :=
  elekesRectLines k k

/-- Cardinality of `elekesLatticePoints k` is `2 * k ^ 3`. -/
public theorem card_elekesLatticePoints (k : ℕ) : (elekesLatticePoints k).card = 2 * k ^ 3 := by
  rw [elekesLatticePoints, card_elekesRectPoints]
  ring

/-- Cardinality of `elekesLatticeLines k` is `k ^ 3`. -/
public theorem card_elekesLatticeLines (k : ℕ) : (elekesLatticeLines k).card = k ^ 3 := by
  rw [elekesLatticeLines, card_elekesRectLines]
  ring

/-- **Matching `Θ(|P|^(2/3) |L|^(2/3))` tightness of Szemerédi–Trotter** on `elekesLattice`
([SzemerediTrotter1983]; [Elekes1997]): `I(P_k, L_k) = k ^ 4` and
`4 * I(P_k, L_k) ^ 3 = |P_k| ^ 2 * |L_k| ^ 2` for every `k : ℕ`. -/
public theorem elekesLattice_incidenceCount_eq (k : ℕ) :
    incidenceCount (elekesLatticePoints k) (elekesLatticeLines k) = k ^ 4 ∧
      4 * (incidenceCount (elekesLatticePoints k) (elekesLatticeLines k)) ^ 3 =
        (elekesLatticePoints k).card ^ 2 * (elekesLatticeLines k).card ^ 2 := by
  have hI : incidenceCount (elekesLatticePoints k) (elekesLatticeLines k) = k ^ 4 := by
    rw [elekesLatticePoints, elekesLatticeLines, elekesRect_incidenceCount]
    ring
  refine ⟨hI, ?_⟩
  rw [hI, card_elekesLatticePoints, card_elekesLatticeLines]
  ring

/-! ### All-field Reiman `K_{2,2}` bound and exact `AG(2, 47)` finite-field barrier -/

section ReimanAndAG2

variable {K : Type*}

/-- Point–line incidence count over an arbitrary field `K`. -/
@[expose] public noncomputable def incidenceCount2 [Ring K]
    (P : Finset (K × K)) (L : Finset (AffineLine2 K)) : ℕ :=
  letI := Classical.propDecidable
  ((P ×ˢ L).filter fun pl => pl.snd.Contains pl.fst).card

/-- `incidenceCount2 P L` equals the sum of point counts per line `ℓ ∈ L`. -/
public theorem incidenceCount2_eq_sum_lines [Ring K]
    (P : Finset (K × K)) (L : Finset (AffineLine2 K))
    [∀ (ℓ : AffineLine2 K) (p : K × K), Decidable (ℓ.Contains p)] :
    incidenceCount2 P L = ∑ ℓ ∈ L, (P.filter fun p => ℓ.Contains p).card := by
  classical
  rw [incidenceCount2, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.card_filter]
  exact Finset.sum_congr rfl fun p _ => by split_ifs <;> rfl

/-- **All-field Reiman `K_{2,2}` incidence bound** ([Reiman1958]): over **every** field `K`,
every finite point set `P` and line set `L` satisfy
`I * (I - |L|) ≤ |L| * |P| * (|P| - 1)`. -/
public theorem reiman_pointLine_all_fields [Field K]
    (P : Finset (K × K)) (L : Finset (AffineLine2 K)) :
    incidenceCount2 P L * (incidenceCount2 P L - L.card) ≤
      L.card * P.card * (P.card - 1) := by
  classical
  let inc : ↥L → ↥P → Bool := fun ℓ p => decide (ℓ.val.Contains p.val)
  have hK22 : ∀ p₁ p₂ : ↥P, p₁ ≠ p₂ →
      (Finset.univ.filter fun ℓ : ↥L => inc ℓ p₁ = true ∧ inc ℓ p₂ = true).card ≤ 1 := by
    intro p₁ p₂ hne
    refine Finset.card_le_one.mpr fun ℓ₁ h₁ ℓ₂ h₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inc, decide_eq_true_eq] at h₁ h₂
    exact Subtype.ext (affineLine2_eq_of_contains_two (Subtype.coe_ne_coe.mpr hne)
      h₁.1 h₁.2 h₂.1 h₂.2)
  have hE : (Finset.univ.filter fun lp : ↥L × ↥P => inc lp.1 lp.2 = true).card =
      incidenceCount2 P L := by
    rw [incidenceCount2_eq_sum_lines, Finset.card_filter, Fintype.sum_prod_type,
      ← Finset.sum_coe_sort L]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.card_filter, ← Finset.sum_coe_sort P]
    exact Finset.sum_congr rfl fun p _ => by simp only [inc, decide_eq_true_eq]
  have hI2 : incidenceCount2 P L ^ 2 ≤ L.card * (P.card * (P.card - 1) + incidenceCount2 P L) := by
    have h := Cslib.Combinatorics.Design.reiman_sq_card_inc_le inc
      (Fintype.card_coe L) (Fintype.card_coe P) hK22
    rwa [hE] at h
  set I := incidenceCount2 P L
  by_cases hle : I ≤ L.card
  · rw [Nat.sub_eq_zero_of_le hle, mul_zero]
    exact Nat.zero_le _
  · have hmul : I * (I - L.card) + I * L.card = I ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_not_ge hle), sq]
    nlinarith

end ReimanAndAG2

section FiniteAffinePlane

variable (K : Type*)

/-- All points of the affine plane `AG(2, K)` over a finite field `K`. -/
@[expose] public def ag2Points [Fintype K] : Finset (K × K) := Finset.univ

/-- All affine lines of `AG(2, K)` over a finite field `K`. -/
@[expose] public def ag2Lines [Fintype K] [DecidableEq K] : Finset (AffineLine2 K) :=
  (Finset.univ.image fun mc : K × K => AffineLine2.nonvert mc.fst mc.snd) ∪
    (Finset.univ.image AffineLine2.vert)

/-- Cardinality of `ag2Points K` is `(Fintype.card K) ^ 2`. -/
public theorem card_ag2Points [Fintype K] :
    (ag2Points K).card = Fintype.card K ^ 2 := by
  simp [ag2Points, Fintype.card_prod, sq]

/-- Cardinality of `ag2Lines K` is `q ^ 2 + q`. -/
public theorem card_ag2Lines [Fintype K] [DecidableEq K] :
    (ag2Lines K).card = Fintype.card K ^ 2 + Fintype.card K := by
  have hdisj : Disjoint
      (Finset.univ.image fun mc : K × K => AffineLine2.nonvert mc.fst mc.snd)
      (Finset.univ.image AffineLine2.vert) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    cases h
  rw [ag2Lines, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by
      simp only [AffineLine2.nonvert.injEq] at h
      exact Prod.ext h.1 h.2),
    Finset.card_image_of_injective _ (fun _ _ => AffineLine2.vert.inj)]
  simp [Fintype.card_prod, sq]

/-- Incidence count of `AG(2, K)` is `q ^ 3 + q ^ 2`, attaining Reiman's bound with equality. -/
public theorem ag2_reiman_eq [Field K] [Fintype K] [DecidableEq K] :
    incidenceCount2 (ag2Points K) (ag2Lines K) = Fintype.card K ^ 3 + Fintype.card K ^ 2 ∧
      incidenceCount2 (ag2Points K) (ag2Lines K) *
          (incidenceCount2 (ag2Points K) (ag2Lines K) - (ag2Lines K).card) =
        (ag2Lines K).card * (ag2Points K).card * ((ag2Points K).card - 1) := by
  have hline : ∀ ℓ ∈ ag2Lines K,
      ((ag2Points K).filter fun p => ℓ.Contains p).card = Fintype.card K := by
    rintro (⟨m, c⟩ | x₀) _
    · have heq : (ag2Points K).filter (fun p => (AffineLine2.nonvert m c).Contains p) =
          Finset.univ.image fun x : K => (x, m * x + c) := by
        ext ⟨x, y⟩
        simp [ag2Points, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).1),
        Finset.card_univ]
    · have heq : (ag2Points K).filter (fun p => (AffineLine2.vert x₀).Contains p) =
          Finset.univ.image fun y : K => (x₀, y) := by
        ext ⟨x, y⟩
        simp [ag2Points, eq_comm]
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.ext_iff.mp h).2),
        Finset.card_univ]
  have hI : incidenceCount2 (ag2Points K) (ag2Lines K) =
      Fintype.card K ^ 3 + Fintype.card K ^ 2 := by
    rw [incidenceCount2_eq_sum_lines, Finset.sum_congr rfl hline, Finset.sum_const, smul_eq_mul,
      card_ag2Lines]
    ring
  refine ⟨hI, ?_⟩
  rw [hI, card_ag2Lines, card_ag2Points]
  have hq : 1 ≤ Fintype.card K := Fintype.card_pos
  have hq2 : 1 ≤ Fintype.card K ^ 2 := by nlinarith
  have hle : Fintype.card K ^ 2 + Fintype.card K ≤ Fintype.card K ^ 3 + Fintype.card K ^ 2 := by
    nlinarith
  zify [hq2, hle]
  ring

end FiniteAffinePlane

/-- **Exact `AG(2, 47)` finite-field barrier:** over `ZMod 47`, `AG(2, 47)` violates the real
Szemerédi–Trotter cube inequality `szemerediTrotter_incidences_le_cube`, proving that real
Euclidean order/geometry is strictly necessary for exponent `4 / 3`. -/
public theorem ag2_violates_real_szemerediTrotter_at_47 :
    (32 : ℝ) * ((ag2Lines (ZMod 47)).card : ℝ) ^ 2 * ((ag2Points (ZMod 47)).card : ℝ) ^ 2 <
      ((incidenceCount2 (ag2Points (ZMod 47)) (ag2Lines (ZMod 47)) : ℝ) -
        (ag2Lines (ZMod 47)).card - 4 * (ag2Points (ZMod 47)).card) ^ 3 := by
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  rw [(ag2_reiman_eq (ZMod 47)).1, card_ag2Lines, card_ag2Points, ZMod.card]
  norm_num

end Cslib.Incidence
