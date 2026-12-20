/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Convexity.OrderedFieldTverbergAndZonotopeEhrhart.MinorGcdAndUnimodular
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# 2D Zonogon Ehrhart Evaluation and Lattice-Triangle Geometry

Purely algebraic, zero-`Real` (`assert_not_exists Real`) 2D lattice-geometry infrastructure backing
Pick's theorem for full-rank zonogons and arbitrary nondegenerate lattice triangles:

1. **2D minor-GCD & Ehrhart evaluation:** `minorGcd_singleton_fin2`, `minorGcd_pair_fin2`,
   `eval_zonotopeEhrhartPoly`, and `eval_zonotopeEhrhartPoly_dim2`
   (`L_{Z(V)}(x) = 1 + zonogonPerim V · x + zonogonArea V · x²`).
2. **Lattice-triangle enumerators & Cramer coordinates:** `InTriangle`, `InTriangleInt`,
   `triangleIntPts`, `triangleBdryPts`, and `mem_trianglePts_iff`.
3. **2D segment, parallelogram-diagonal, and boundary lattice-point counts:**
   `card_zonotopeRelInt_parallelogram_eq` and `card_triangleBdryPts_eq`.

## Main definitions

* `Cslib.Combinatorics.OrderedFieldConvexity.zonogonPerim`,
  `Cslib.Combinatorics.OrderedFieldConvexity.zonogonArea`: half-perimeter lattice count and area
  sum of a 2D integer generator family.
* `Cslib.Combinatorics.OrderedFieldConvexity.InTriangle`,
  `Cslib.Combinatorics.OrderedFieldConvexity.InTriangleInt`: closed and strict interior barycentric
  membership in a lattice triangle `conv{p₀, p₁, p₂} ⊂ ℚ²`.
* `Cslib.Combinatorics.OrderedFieldConvexity.triangleIntPts`,
  `Cslib.Combinatorics.OrderedFieldConvexity.triangleBdryPts`: computable finite sets of interior
  and boundary integer lattice points of `conv{p₀, p₁, p₂}`.

## Main results

* `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd_singleton_fin2`,
  `Cslib.Combinatorics.OrderedFieldConvexity.minorGcd_pair_fin2`: explicit 2D minor-gcd formulas.
* `Cslib.Combinatorics.OrderedFieldConvexity.eval_zonotopeEhrhartPoly_dim2`: quadratic evaluation
  of the 2D zonogon Ehrhart polynomial.
* `Cslib.Combinatorics.OrderedFieldConvexity.mem_trianglePts_iff`: exact membership
  characterization for `triangleIntPts` and `triangleBdryPts`.
* `Cslib.Combinatorics.OrderedFieldConvexity.card_zonotopeRelInt_parallelogram_eq`,
  `Cslib.Combinatorics.OrderedFieldConvexity.card_triangleBdryPts_eq`: parallelogram diagonal
  splitting and exact boundary lattice-point count for nondegenerate lattice triangles.

## Implementation notes

A single `2 × 2` Cramer coordinate layer (`det2`, `basis2Coord1`, `basis2Coord2`, and
`basis2_coord_iff`) together with a shared lattice-segment parameterization
(`lattice_segment_param`) and open-diagonal counter (`card_eq_openDiag_of_iff`) drives both the
enumerator soundness proof (`mem_trianglePts_iff`) and the parallelogram/boundary decompositions.

## References

* G. C. Shephard, *Combinatorial properties of associated zonotopes*, Canad. J. Math. 26:302–321,
  1974 [Shephard1974].
* G. Pick, *Geometrisches zur Zahlenlehre*, Sitzungsber. Lotos Prag 19:311–319, 1899 [Pick1899].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.OrderedFieldConvexity

open Finset

/-! ### 2D Minor-GCD Formulas and Quadratic Zonogon Ehrhart Evaluation -/

section Dim2Ehrhart

/-- Sum of generator lattice-segment lengths `∑ k, gcd (V k 0) (V k 1)` for a 2D zonogon. -/
abbrev zonogonPerim {m : ℕ} (V : Fin m → Fin 2 → ℤ) : ℕ :=
  ∑ k : Fin m, (V k 0).gcd (V k 1)

/-- Area sum `∑_{a < b} |det(V a, V b)|` of a 2D integer zonogon. -/
abbrev zonogonArea {m : ℕ} (V : Fin m → Fin 2 → ℤ) : ℕ :=
  ∑ p ∈ univ.filter (fun p : Fin m × Fin m => p.fst < p.snd),
    (V p.fst 0 * V p.snd 1 - V p.fst 1 * V p.snd 0).natAbs

/-- Evaluation of `zonotopeEhrhartPoly V` at an integer `x`. -/
theorem eval_zonotopeEhrhartPoly {m d : ℕ} (V : Fin m → Fin d → ℤ) (x : ℤ) :
    (zonotopeEhrhartPoly V).eval x =
      ∑ I : Finset (Fin m), (minorGcd V I : ℤ) * x ^ I.card := by
  unfold zonotopeEhrhartPoly
  change (Polynomial.evalRingHom x) _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp [Polynomial.evalRingHom]

private theorem minorGcd_eq_zero_of_card_gt {m d : ℕ} (V : Fin m → Fin d → ℤ)
    (I : Finset (Fin m)) (hgt : d < I.card) : minorGcd V I = 0 := by
  unfold minorGcd
  have hemp : (univ.filter fun C : Finset (Fin d) => C.card = I.card) = ∅ := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have hle : C.card ≤ d := (Finset.card_le_univ C).trans_eq (by simp)
    omega
  rw [hemp, Finset.gcd_empty]

/-- For 2D integer generators, the singleton minor gcd equals `gcd (V k 0) (V k 1)`. -/
theorem minorGcd_singleton_fin2 {m : ℕ} (V : Fin m → Fin 2 → ℤ) (k : Fin m) :
    minorGcd V {k} = (V k 0).gcd (V k 1) := by
  unfold minorGcd
  have hfilt : (univ.filter fun C : Finset (Fin 2) =>
      C.card = ({k} : Finset (Fin m)).card) = {{0}, {1}} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_singleton,
      Finset.card_eq_one, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ => by fin_cases a <;> simp [ha],
      fun h => by rcases h with rfl | rfl <;> exact ⟨_, rfl⟩⟩
  rw [hfilt, Finset.gcd_insert, Finset.gcd_singleton, normalize_eq]
  have h01 : ∀ a : Fin 2,
      (if h : ({a} : Finset (Fin 2)).card = ({k} : Finset (Fin m)).card then
        (Matrix.of fun (r c : Fin ({k} : Finset (Fin m)).card) =>
          V (({k} : Finset (Fin m)).orderEmbOfFin rfl r)
            (({a} : Finset (Fin 2)).orderEmbOfFin h c)).det.natAbs
      else 0) = (V k a).natAbs := fun a => by
    have hcard : ({a} : Finset (Fin 2)).card = ({k} : Finset (Fin m)).card := by simp
    rw [dite_eq_left hcard]
    let e : Fin ({k} : Finset (Fin m)).card ≃ Fin 1 := finCongr (Finset.card_singleton k)
    have hdet : (Matrix.of fun (r c : Fin ({k} : Finset (Fin m)).card) =>
        V (({k} : Finset (Fin m)).orderEmbOfFin rfl r)
          (({a} : Finset (Fin 2)).orderEmbOfFin hcard c)).det = V k a := by
      rw [← Matrix.det_reindex_self e, Matrix.det_fin_one]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
        Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem _ _ _)]
    rw [hdet]
  rw [h01 0, h01 1]
  rfl

/-- For 2D integer generators, the pair minor gcd on `{a, b}` (`a < b`) is `|det(V a, V b)|`. -/
theorem minorGcd_pair_fin2 {m : ℕ} (V : Fin m → Fin 2 → ℤ) {a b : Fin m}
    (hab : a < b) :
    minorGcd V {a, b} = (V a 0 * V b 1 - V a 1 * V b 0).natAbs := by
  unfold minorGcd
  have hcard : ({a, b} : Finset (Fin m)).card = 2 := Finset.card_pair hab.ne
  have hfilt : (univ.filter fun C : Finset (Fin 2) =>
      C.card = ({a, b} : Finset (Fin m)).card) = {univ} := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard, Finset.mem_singleton]
    rw [← Finset.card_eq_iff_eq_univ]
    simp
  have hu : (univ : Finset (Fin 2)).card = ({a, b} : Finset (Fin m)).card := by simp [hcard]
  rw [hfilt, Finset.gcd_singleton, normalize_eq, dite_eq_left hu]
  have hab_emb : ∀ r : Fin 2, ({a, b} : Finset (Fin m)).orderEmbOfFin hcard r = ![a, b] r :=
    fun r => (congrFun (Finset.orderEmbOfFin_unique hcard
      (fun i => by fin_cases i <;> simp)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all)) r).symm
  have hu2 : (univ : Finset (Fin 2)).card = 2 := by simp
  have hu_emb : ∀ c : Fin 2, (univ : Finset (Fin 2)).orderEmbOfFin hu2 c = c :=
    fun c => (congrFun (Finset.orderEmbOfFin_unique hu2 (fun _ => Finset.mem_univ _)
      strictMono_id) c).symm
  have hdet : ∀ (n : ℕ) (hn : ({a, b} : Finset (Fin m)).card = n)
      (hu' : (univ : Finset (Fin 2)).card = n), n = 2 →
      (Matrix.of fun (r c : Fin n) =>
        V (({a, b} : Finset (Fin m)).orderEmbOfFin hn r)
          ((univ : Finset (Fin 2)).orderEmbOfFin hu' c)).det =
        V a 0 * V b 1 - V a 1 * V b 0 := by
    rintro _ hn hu' rfl
    rw [Matrix.det_fin_two]
    simp [hab_emb, hu_emb]
  rw [hdet _ rfl hu hcard]

/-- Quadratic evaluation formula for the Ehrhart polynomial of a 2D zonogon:
`L_{Z(V)}(x) = 1 + zonogonPerim V · x + zonogonArea V · x²`. -/
theorem eval_zonotopeEhrhartPoly_dim2 {m : ℕ} (V : Fin m → Fin 2 → ℤ) (x : ℤ) :
    (zonotopeEhrhartPoly V).eval x =
      1 + (zonogonPerim V : ℤ) * x + (zonogonArea V : ℤ) * x ^ 2 := by
  rw [eval_zonotopeEhrhartPoly]
  let f : Finset (Fin m) → ℤ := fun I => (minorGcd V I : ℤ) * x ^ I.card
  have hsub : ∑ I : Finset (Fin m), f I =
      ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), f I := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun I _ hI => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hI
    simp [f, minorGcd_eq_zero_of_card_gt V I hI]
  have hsplit : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card ≤ 2), f I =
      ∑ k ∈ ({0, 1, 2} : Finset ℕ),
        ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = k), f I := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := ({0, 1, 2} : Finset ℕ))
      (fun I hI => by
        have hle := (Finset.mem_filter.mp hI).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega)]
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr (by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega) fun _ _ => rfl
  rw [hsub, hsplit, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ← add_assoc]
  have h0 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 0), f I = 1 := by
    have hf0 : univ.filter (fun I : Finset (Fin m) => I.card = 0) = {∅} := by
      ext I
      simp [Finset.card_eq_zero]
    rw [hf0, Finset.sum_singleton]
    simp [f, minorGcd_empty]
  have h1 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 1), f I =
      (zonogonPerim V : ℤ) * x := by
    rw [Nat.cast_sum, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun k _ => ({k} : Finset (Fin m))) (fun _ _ => by simp)
      (fun _ _ _ _ h => Finset.singleton_injective h)
      (fun I hI => let ⟨k, hk⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hI).2
        ⟨k, Finset.mem_univ _, hk.symm⟩)
      (fun k _ => by simp [f, minorGcd_singleton_fin2 V k])
  have h2 : ∑ I ∈ univ.filter (fun I : Finset (Fin m) => I.card = 2), f I =
      (zonogonArea V : ℤ) * x ^ 2 := by
    rw [Nat.cast_sum, Finset.sum_mul]
    symm
    refine Finset.sum_bij (fun p _ => ({p.fst, p.snd} : Finset (Fin m)))
      (fun p hp => by simp [Finset.card_pair (Finset.mem_filter.mp hp).2.ne])
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have hlt1 : p₁.fst < p₁.snd := (Finset.mem_filter.mp hp₁).2
        have hlt2 : p₂.fst < p₂.snd := (Finset.mem_filter.mp hp₂).2
        have h1 : p₁.fst = p₂.fst ∨ p₁.fst = p₂.snd := by
          simpa using (Finset.ext_iff.mp heq p₁.fst).mp (by simp)
        have h2 : p₁.snd = p₂.fst ∨ p₁.snd = p₂.snd := by
          simpa using (Finset.ext_iff.mp heq p₁.snd).mp (by simp)
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hlt1.ne
        · exact Prod.ext h1 h2
        · exact absurd (h1 ▸ h2 ▸ hlt1) (lt_asymm hlt2)
        · exact absurd (h1.trans h2.symm) hlt1.ne)
      (fun I hI => by
        obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hI).2
        rcases lt_or_gt_of_ne hne with hab | hba
        · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, rfl⟩
        · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, Finset.pair_comm b a⟩)
      (fun p hp => by
        have hlt : p.fst < p.snd := (Finset.mem_filter.mp hp).2
        simp [f, minorGcd_pair_fin2 V hlt, Finset.card_pair hlt.ne])
  rw [h0, h1, h2]

end Dim2Ehrhart

/-! ### Lattice-Triangle Definitions and Unified 2D Cramer Coordinates -/

section LatticeTriangleCramer

/-- Closed rational barycentric membership in the lattice triangle `conv{p₀, p₁, p₂} ⊂ ℚ²`. -/
@[expose] def InTriangle (p₀ p₁ p₂ z : Fin 2 → ℤ) : Prop :=
  ∃ a b c : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
    ∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)

/-- Strict interior rational barycentric membership in `conv{p₀, p₁, p₂} ⊂ ℚ²`. -/
@[expose] def InTriangleInt (p₀ p₁ p₂ z : Fin 2 → ℤ) : Prop :=
  ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
    ∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)

/-- Computable finite set of strict interior integer lattice points in `conv{p₀, p₁, p₂}`. -/
@[expose] def triangleIntPts (p₀ p₁ p₂ : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  let det : ℤ := (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)
  let s : ℤ := if 0 < det then 1 else -1
  let minX := min (p₀ 0) (min (p₁ 0) (p₂ 0))
  let maxX := max (p₀ 0) (max (p₁ 0) (p₂ 0))
  let minY := min (p₀ 1) (min (p₁ 1) (p₂ 1))
  let maxY := max (p₀ 1) (max (p₁ 1) (p₂ 1))
  ((Finset.Icc minX maxX ×ˢ Finset.Icc minY maxY).image
      (fun p => fun j : Fin 2 => if j.val = 0 then p.fst else p.snd)).filter fun z =>
    let u := (z 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (z 1 - p₀ 1) * (p₂ 0 - p₀ 0)
    let v := (p₁ 0 - p₀ 0) * (z 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (z 0 - p₀ 0)
    0 < s * u ∧ 0 < s * v ∧ s * u + s * v < s * det

/-- Computable finite set of boundary integer lattice points on `conv{p₀, p₁, p₂}`. -/
@[expose] def triangleBdryPts (p₀ p₁ p₂ : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  let det : ℤ := (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0)
  let s : ℤ := if 0 < det then 1 else -1
  let minX := min (p₀ 0) (min (p₁ 0) (p₂ 0))
  let maxX := max (p₀ 0) (max (p₁ 0) (p₂ 0))
  let minY := min (p₀ 1) (min (p₁ 1) (p₂ 1))
  let maxY := max (p₀ 1) (max (p₁ 1) (p₂ 1))
  ((Finset.Icc minX maxX ×ˢ Finset.Icc minY maxY).image
      (fun p => fun j : Fin 2 => if j.val = 0 then p.fst else p.snd)).filter fun z =>
    let u := (z 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (z 1 - p₀ 1) * (p₂ 0 - p₀ 0)
    let v := (p₁ 0 - p₀ 0) * (z 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (z 0 - p₀ 0)
    (0 ≤ s * u ∧ 0 ≤ s * v ∧ s * u + s * v ≤ s * det) ∧
      ¬ (0 < s * u ∧ 0 < s * v ∧ s * u + s * v < s * det)

/-- `2 × 2` integer determinant `u 0 * v 1 - u 1 * v 0`. -/
private abbrev det2 (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

/-- First rational coordinate of `w` in the 2D integer basis `{v₁, v₂}`. -/
private def basis2Coord1 (v₁ v₂ w : Fin 2 → ℤ) : ℚ :=
  (det2 w v₂ : ℚ) / (det2 v₁ v₂ : ℚ)

/-- Second rational coordinate of `w` in the 2D integer basis `{v₁, v₂}`. -/
private def basis2Coord2 (v₁ v₂ w : Fin 2 → ℤ) : ℚ :=
  (det2 v₁ w : ℚ) / (det2 v₁ v₂ : ℚ)

/-- Coordinates of `w` in `{v₁, v₂}` lie in the open unit square `(0, 1) × (0, 1)`. -/
private structure InBasis2OpenSquare (v₁ v₂ w : Fin 2 → ℤ) : Prop where
  coord1_pos : 0 < basis2Coord1 v₁ v₂ w
  coord1_lt_one : basis2Coord1 v₁ v₂ w < 1
  coord2_pos : 0 < basis2Coord2 v₁ v₂ w
  coord2_lt_one : basis2Coord2 v₁ v₂ w < 1

/-- Coordinates of `w` in `{v₁, v₂}` lie in the open simplex `c₁ > 0, c₂ > 0, c₁ + c₂ < 1`. -/
private structure InBasis2OpenTriangle (v₁ v₂ w : Fin 2 → ℤ) : Prop where
  coord1_pos : 0 < basis2Coord1 v₁ v₂ w
  coord2_pos : 0 < basis2Coord2 v₁ v₂ w
  sum_lt_one : basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w < 1

/-- Coordinates of `w` in `{v₁, v₂}` lie in the closed simplex `c₁ ≥ 0, c₂ ≥ 0, c₁ + c₂ ≤ 1`. -/
private structure InBasis2ClosedTriangle (v₁ v₂ w : Fin 2 → ℤ) : Prop where
  coord1_nonneg : 0 ≤ basis2Coord1 v₁ v₂ w
  coord2_nonneg : 0 ≤ basis2Coord2 v₁ v₂ w
  sum_le_one : basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w ≤ 1

/-- Coordinates of `w` in `{v₁, v₂}` lie on the open diagonal `c₁ > 0, c₂ > 0, c₁ + c₂ = 1`. -/
private structure OnBasis2OpenDiag (v₁ v₂ w : Fin 2 → ℤ) : Prop where
  coord1_pos : 0 < basis2Coord1 v₁ v₂ w
  coord2_pos : 0 < basis2Coord2 v₁ v₂ w
  sum_eq_one : basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w = 1

/-- Unique rational coordinates in a nondegenerate integer basis `{v₁, v₂}` of `ℚ²`. -/
private theorem basis2_coord_iff (v₁ v₂ : Fin 2 → ℤ)
    (hdet : det2 v₁ v₂ ≠ 0) (w : Fin 2 → ℤ) (a b : ℚ) :
    (∀ j : Fin 2, (w j : ℚ) = a * (v₁ j : ℚ) + b * (v₂ j : ℚ)) ↔
      (a = basis2Coord1 v₁ v₂ w ∧ b = basis2Coord2 v₁ v₂ w) := by
  have hdetQ : (det2 v₁ v₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdet
  constructor
  · intro hw
    have h0 := hw 0
    have h1 := hw 1
    refine ⟨?_, ?_⟩
    · rw [basis2Coord1, eq_div_iff hdetQ]
      push_cast
      linear_combination -(v₂ 1 : ℚ) * h0 + (v₂ 0 : ℚ) * h1
    · rw [basis2Coord2, eq_div_iff hdetQ]
      push_cast
      linear_combination (v₁ 1 : ℚ) * h0 - (v₁ 0 : ℚ) * h1
  · rintro ⟨rfl, rfl⟩ j
    dsimp only [basis2Coord1, basis2Coord2]
    apply mul_right_cancel₀ hdetQ
    field_simp [hdetQ]
    fin_cases j <;> push_cast <;> ring

private theorem basis2_bary_iff (p₀ p₁ p₂ z : Fin 2 → ℤ)
    (hdet : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) {a b c : ℚ} (habc : a + b + c = 1) :
    (∀ j : Fin 2, (z j : ℚ) = a * (p₀ j : ℚ) + b * (p₁ j : ℚ) + c * (p₂ j : ℚ)) ↔
      (b = basis2Coord1 (p₁ - p₀) (p₂ - p₀) (z - p₀) ∧
       c = basis2Coord2 (p₁ - p₀) (p₂ - p₀) (z - p₀)) := by
  rw [← basis2_coord_iff (p₁ - p₀) (p₂ - p₀) hdet (z - p₀) b c]
  refine forall_congr' fun j => ?_
  have ha : a = 1 - b - c := by linarith
  simp only [Pi.sub_apply, Int.cast_sub, ha]
  constructor <;> intro h <;> linarith

private theorem inTriangle_iff_basis2 (p₀ p₁ p₂ z : Fin 2 → ℤ)
    (hdet : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    InTriangle p₀ p₁ p₂ z ↔ InBasis2ClosedTriangle (p₁ - p₀) (p₂ - p₀) (z - p₀) := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, habc, hz⟩
    obtain ⟨rfl, rfl⟩ := (basis2_bary_iff p₀ p₁ p₂ z hdet habc).mp hz
    exact ⟨hb, hc, by linarith⟩
  · rintro ⟨hb, hc, hsum⟩
    exact ⟨1 - basis2Coord1 (p₁ - p₀) (p₂ - p₀) (z - p₀) -
        basis2Coord2 (p₁ - p₀) (p₂ - p₀) (z - p₀),
      _, _, by linarith, hb, hc, by ring,
      (basis2_bary_iff p₀ p₁ p₂ z hdet (by ring)).mpr ⟨rfl, rfl⟩⟩

private theorem inTriangleInt_iff_basis2 (p₀ p₁ p₂ z : Fin 2 → ℤ)
    (hdet : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) :
    InTriangleInt p₀ p₁ p₂ z ↔ InBasis2OpenTriangle (p₁ - p₀) (p₂ - p₀) (z - p₀) := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, habc, hz⟩
    obtain ⟨rfl, rfl⟩ := (basis2_bary_iff p₀ p₁ p₂ z hdet habc).mp hz
    exact ⟨hb, hc, by linarith⟩
  · rintro ⟨hb, hc, hsum⟩
    exact ⟨1 - basis2Coord1 (p₁ - p₀) (p₂ - p₀) (z - p₀) -
        basis2Coord2 (p₁ - p₀) (p₂ - p₀) (z - p₀),
      _, _, by linarith, hb, hc, by ring,
      (basis2_bary_iff p₀ p₁ p₂ z hdet (by ring)).mpr ⟨rfl, rfl⟩⟩

private theorem cramer_sign_iff {s d u v : ℤ} (hsd : 0 < s * d) :
    ((0 ≤ (u : ℚ) / (d : ℚ) ∧ 0 ≤ (v : ℚ) / (d : ℚ) ∧ (u : ℚ) / (d : ℚ) + (v : ℚ) / (d : ℚ) ≤ 1) ↔
      (0 ≤ s * u ∧ 0 ≤ s * v ∧ s * u + s * v ≤ s * d)) ∧
    ((0 < (u : ℚ) / (d : ℚ) ∧ 0 < (v : ℚ) / (d : ℚ) ∧ (u : ℚ) / (d : ℚ) + (v : ℚ) / (d : ℚ) < 1) ↔
      (0 < s * u ∧ 0 < s * v ∧ s * u + s * v < s * d)) := by
  have hsdQ : (0 : ℚ) < ((s * d : ℤ) : ℚ) := Int.cast_pos.mpr hsd
  have hsne : (s : ℚ) ≠ 0 := fun h => by simp [h] at hsdQ
  have hq : ∀ x : ℤ, (x : ℚ) / (d : ℚ) = ((s * x : ℤ) : ℚ) / ((s * d : ℤ) : ℚ) := fun x => by
    push_cast
    exact (mul_div_mul_left (x : ℚ) (d : ℚ) hsne).symm
  rw [hq u, hq v, ← add_div, ← Int.cast_add]
  simp only [div_nonneg_iff, div_pos_iff, div_le_one hsdQ, div_lt_one hsdQ, hsdQ.le, hsdQ,
    and_true, not_le.mpr hsdQ, not_lt.mpr hsdQ.le, and_false, or_false]
  norm_cast

private theorem inTriangle_mem_box (p₀ p₁ p₂ z : Fin 2 → ℤ) (hz : InTriangle p₀ p₁ p₂ z) :
    z ∈ ((Finset.Icc (min (p₀ 0) (min (p₁ 0) (p₂ 0))) (max (p₀ 0) (max (p₁ 0) (p₂ 0))) ×ˢ
      Finset.Icc (min (p₀ 1) (min (p₁ 1) (p₂ 1))) (max (p₀ 1) (max (p₁ 1) (p₂ 1)))).image
      (fun p => fun j : Fin 2 => if j.val = 0 then p.fst else p.snd)) := by
  obtain ⟨a, b, c, ha, hb, hc, habc, heq⟩ := hz
  have hcoord : ∀ j : Fin 2,
      min (p₀ j) (min (p₁ j) (p₂ j)) ≤ z j ∧ z j ≤ max (p₀ j) (max (p₁ j) (p₂ j)) := by
    intro j
    let mn : ℤ := min (p₀ j) (min (p₁ j) (p₂ j))
    let mx : ℤ := max (p₀ j) (max (p₁ j) (p₂ j))
    have hlo : (mn : ℚ) ≤ (z j : ℚ) := by
      have h0 : a * (mn : ℚ) ≤ a * (p₀ j : ℚ) :=
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr (min_le_left _ _)) ha
      have h1 : b * (mn : ℚ) ≤ b * (p₁ j : ℚ) :=
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((min_le_right _ _).trans (min_le_left _ _))) hb
      have h2 : c * (mn : ℚ) ≤ c * (p₂ j : ℚ) :=
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((min_le_right _ _).trans (min_le_right _ _))) hc
      rw [heq j]
      have hsum : (mn : ℚ) = a * (mn : ℚ) + b * (mn : ℚ) + c * (mn : ℚ) := by
        linear_combination -(mn : ℚ) * habc
      linarith
    have hhi : (z j : ℚ) ≤ (mx : ℚ) := by
      have h0 : a * (p₀ j : ℚ) ≤ a * (mx : ℚ) :=
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr (le_max_left _ _)) ha
      have h1 : b * (p₁ j : ℚ) ≤ b * (mx : ℚ) :=
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))) hb
      have h2 : c * (p₂ j : ℚ) ≤ c * (mx : ℚ) :=
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))) hc
      rw [heq j]
      have hsum : (mx : ℚ) = a * (mx : ℚ) + b * (mx : ℚ) + c * (mx : ℚ) := by
        linear_combination -(mx : ℚ) * habc
      linarith
    exact ⟨Int.cast_le.mp hlo, Int.cast_le.mp hhi⟩
  rw [Finset.mem_image]
  exact ⟨(z 0, z 1), Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (hcoord 0), Finset.mem_Icc.mpr (hcoord 1)⟩,
    funext fun j => by fin_cases j <;> rfl⟩

/-- Exact membership characterization for `triangleIntPts` and `triangleBdryPts` (handling both
positive and negative determinant orientation). -/
theorem mem_trianglePts_iff (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0)
    (z : Fin 2 → ℤ) :
    (z ∈ triangleIntPts p₀ p₁ p₂ ↔ InTriangleInt p₀ p₁ p₂ z) ∧
    (z ∈ triangleBdryPts p₀ p₁ p₂ ↔ InTriangle p₀ p₁ p₂ z ∧ ¬ InTriangleInt p₀ p₁ p₂ z) := by
  let d := det2 (p₁ - p₀) (p₂ - p₀)
  let s : ℤ := if 0 < d then 1 else -1
  have hsd : 0 < s * d := by
    dsimp only [s]
    split_ifs with hp
    · linarith
    · linarith [lt_of_le_of_ne (not_lt.mp hp) hdet]
  have ⟨hcl_s, hint_s⟩ := cramer_sign_iff (u := det2 (z - p₀) (p₂ - p₀))
    (v := det2 (p₁ - p₀) (z - p₀)) hsd
  have hcl_iff : InTriangle p₀ p₁ p₂ z ↔
      0 ≤ s * det2 (z - p₀) (p₂ - p₀) ∧ 0 ≤ s * det2 (p₁ - p₀) (z - p₀) ∧
        s * det2 (z - p₀) (p₂ - p₀) + s * det2 (p₁ - p₀) (z - p₀) ≤ s * d :=
    (inTriangle_iff_basis2 p₀ p₁ p₂ z hdet).trans
      ⟨fun h => hcl_s.mp ⟨h.coord1_nonneg, h.coord2_nonneg, h.sum_le_one⟩,
        fun h => by
          obtain ⟨h1, h2, h3⟩ := hcl_s.mpr h
          exact ⟨h1, h2, h3⟩⟩
  have hint_iff : InTriangleInt p₀ p₁ p₂ z ↔
      0 < s * det2 (z - p₀) (p₂ - p₀) ∧ 0 < s * det2 (p₁ - p₀) (z - p₀) ∧
        s * det2 (z - p₀) (p₂ - p₀) + s * det2 (p₁ - p₀) (z - p₀) < s * d :=
    (inTriangleInt_iff_basis2 p₀ p₁ p₂ z hdet).trans
      ⟨fun h => hint_s.mp ⟨h.coord1_pos, h.coord2_pos, h.sum_lt_one⟩,
        fun h => by
          obtain ⟨h1, h2, h3⟩ := hint_s.mpr h
          exact ⟨h1, h2, h3⟩⟩
  refine ⟨?_, ?_⟩
  · unfold triangleIntPts
    simp only [Finset.mem_filter]
    exact ⟨fun h => hint_iff.mpr h.2, fun h =>
      ⟨inTriangle_mem_box p₀ p₁ p₂ z (let ⟨a, b, c, ha, hb, hc, habc, heq⟩ := h
        ⟨a, b, c, ha.le, hb.le, hc.le, habc, heq⟩), hint_iff.mp h⟩⟩
  · unfold triangleBdryPts
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨hcl_iff.mpr h.2.1, fun hi => h.2.2 (hint_iff.mp hi)⟩,
      fun ⟨hcl, hnot⟩ => ⟨inTriangle_mem_box p₀ p₁ p₂ z hcl, hcl_iff.mp hcl,
        fun hi => hnot (hint_iff.mpr hi)⟩⟩

end LatticeTriangleCramer

/-! ### 2D Lattice Segments, Parallelogram Diagonal Splitting, and Triangle Boundary -/

section TriangleDecomposition

/-- Primitive lattice-step parameterization of every rational multiple `c • v ∈ ℤ²` of a nonzero
2D integer vector `v`. -/
private theorem lattice_segment_param (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    let g : ℕ := (v 0).gcd (v 1)
    0 < g ∧ ∃ f : ℤ → Fin 2 → ℤ, Function.Injective f ∧
      ∀ (w : Fin 2 → ℤ) (c : ℚ),
        (∀ j : Fin 2, (w j : ℚ) = c * (v j : ℚ)) ↔
          ∃ k : ℤ, w = f k ∧ c = (k : ℚ) / (g : ℚ) := by
  let g : ℕ := (v 0).gcd (v 1)
  have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext fun j => by fin_cases j <;> simp [hall.1, hall.2])
  have hg_pos : 0 < g := hv_or.elim (Int.gcd_pos_of_ne_zero_left _) (Int.gcd_pos_of_ne_zero_right _)
  have hgQ_pos : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  let u : Fin 2 → ℤ := fun j => v j / (g : ℤ)
  have hu : ∀ j : Fin 2, u j * (g : ℤ) = v j := fun j => by
    fin_cases j
    · exact Int.ediv_mul_cancel (Int.gcd_dvd_left (v 0) (v 1))
    · exact Int.ediv_mul_cancel (Int.gcd_dvd_right (v 0) (v 1))
  have hbez : v 0 * Int.gcdA (v 0) (v 1) + v 1 * Int.gcdB (v 0) (v 1) = (g : ℤ) :=
    (Int.gcd_eq_gcd_ab (v 0) (v 1)).symm
  let f : ℤ → Fin 2 → ℤ := fun k j => k * u j
  have hf_coord : ∀ (k : ℤ) (j : Fin 2),
      (f k j : ℚ) = (k : ℚ) / (g : ℚ) * (v j : ℚ) := fun k j => by
    have hujQ : (u j : ℚ) * (g : ℚ) = (v j : ℚ) := by exact_mod_cast hu j
    dsimp only [f]
    push_cast
    rw [← hujQ]
    field_simp [hgQ_pos.ne']
  have hf_inj : Function.Injective f := fun k₁ k₂ h => by
    have hcoord : ∀ j : Fin 2, v j ≠ 0 → k₁ = k₂ := fun j hne =>
      mul_right_cancel₀ (fun hz => hne (by simpa [hz] using (hu j).symm)) (congrFun h j)
    exact hv_or.elim (hcoord 0) (hcoord 1)
  refine ⟨hg_pos, f, hf_inj, fun w c => ⟨fun hw => ?_, ?_⟩⟩
  · let k : ℤ := Int.gcdA (v 0) (v 1) * w 0 + Int.gcdB (v 0) (v 1) * w 1
    have hbezQ : (v 0 : ℚ) * (Int.gcdA (v 0) (v 1) : ℚ) +
        (v 1 : ℚ) * (Int.gcdB (v 0) (v 1) : ℚ) = (g : ℚ) := by exact_mod_cast hbez
    have hkQ : (k : ℚ) = c * (g : ℚ) := by
      dsimp only [k]
      push_cast
      rw [hw 0, hw 1]
      linear_combination c * hbezQ
    have hc_eq : c = (k : ℚ) / (g : ℚ) := (eq_div_iff hgQ_pos.ne').mpr hkQ.symm
    exact ⟨k, funext fun j => by
      have hj : (w j : ℚ) = (f k j : ℚ) := by rw [hw j, hc_eq, hf_coord k j]
      exact_mod_cast hj, hc_eq⟩
  · rintro ⟨k, rfl, rfl⟩ j
    exact hf_coord k j

private theorem card_lattice_segment_closed (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    ∃ S : Finset (Fin 2 → ℤ),
      (∀ w, w ∈ S ↔ ∃ c : ℚ, 0 ≤ c ∧ c ≤ 1 ∧ ∀ j : Fin 2, (w j : ℚ) = c * (v j : ℚ)) ∧
      S.card = (v 0).gcd (v 1) + 1 := by
  obtain ⟨hg_pos, f, hf_inj, hparam⟩ := lattice_segment_param v hv
  let g : ℕ := (v 0).gcd (v 1)
  have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  refine ⟨(Finset.Icc (0 : ℤ) (g : ℤ)).image f, fun w => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k, ⟨hk0, hkg⟩, rfl⟩
      exact ⟨(k : ℚ) / (g : ℚ), div_nonneg (by exact_mod_cast hk0) hgQ.le,
        (div_le_one hgQ).mpr (by exact_mod_cast hkg), (hparam (f k) _).mpr ⟨k, rfl, rfl⟩⟩
    · rintro ⟨c, hc0, hc1, hw⟩
      obtain ⟨k, rfl, rfl⟩ := (hparam w c).mp hw
      have hk0 : (0 : ℚ) ≤ (k : ℚ) := (div_nonneg_iff.mp hc0).resolve_right
        (fun h => not_le.mpr hgQ h.2) |>.1
      have hkg : (k : ℚ) ≤ (g : ℚ) := (div_le_one hgQ).mp hc1
      exact ⟨k, ⟨by exact_mod_cast hk0, by exact_mod_cast hkg⟩, rfl⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Int.card_Icc]
    omega

private theorem card_lattice_segment_open (v : Fin 2 → ℤ) (hv : v ≠ 0) :
    ∃ S : Finset (Fin 2 → ℤ),
      (∀ w, w ∈ S ↔ ∃ c : ℚ, 0 < c ∧ c < 1 ∧ ∀ j : Fin 2, (w j : ℚ) = c * (v j : ℚ)) ∧
      S.card = (v 0).gcd (v 1) - 1 := by
  obtain ⟨hg_pos, f, hf_inj, hparam⟩ := lattice_segment_param v hv
  let g : ℕ := (v 0).gcd (v 1)
  have hgQ : (0 : ℚ) < (g : ℚ) := Nat.cast_pos.mpr hg_pos
  refine ⟨(Finset.Ioo (0 : ℤ) (g : ℤ)).image f, fun w => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_Ioo]
    constructor
    · rintro ⟨k, ⟨hk0, hkg⟩, rfl⟩
      exact ⟨(k : ℚ) / (g : ℚ), div_pos (Int.cast_pos.mpr hk0) hgQ,
        (div_lt_one hgQ).mpr (by exact_mod_cast hkg), (hparam (f k) _).mpr ⟨k, rfl, rfl⟩⟩
    · rintro ⟨c, hc0, hc1, hw⟩
      obtain ⟨k, rfl, rfl⟩ := (hparam w c).mp hw
      have hk0 : (0 : ℚ) < (k : ℚ) := (div_pos_iff.mp hc0).resolve_right
        (fun h => not_lt.mpr hgQ.le h.2) |>.1
      have hkg : (k : ℚ) < (g : ℚ) := (div_lt_one hgQ).mp hc1
      exact ⟨k, ⟨by exact_mod_cast hk0, by exact_mod_cast hkg⟩, rfl⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Int.card_Ioo]
    omega

private theorem mem_zonotopeRelInt_parallelogram_iff (v₁ v₂ : Fin 2 → ℤ)
    (hdet : det2 v₁ v₂ ≠ 0) (w : Fin 2 → ℤ) :
    w ∈ zonotopeRelIntLatticePts ![v₁, v₂] 1 ↔ InBasis2OpenSquare v₁ v₂ w := by
  rw [(mem_zonotopeLatticePts_iff ![v₁, v₂] 1 w).2]
  constructor
  · rintro ⟨lam, hlam, heq⟩
    have hrep : ∀ j : Fin 2, (w j : ℚ) = lam 0 * (v₁ j : ℚ) + lam 1 * (v₂ j : ℚ) := fun j => by
      simpa [Fin.sum_univ_two] using heq j
    obtain ⟨h1, h2⟩ := (basis2_coord_iff v₁ v₂ hdet w (lam 0) (lam 1)).mp hrep
    exact ⟨h1 ▸ (hlam 0).1, by simpa [← h1] using (hlam 0).2,
      h2 ▸ (hlam 1).1, by simpa [← h2] using (hlam 1).2⟩
  · rintro ⟨h1l, h1r, h2l, h2r⟩
    refine ⟨![basis2Coord1 v₁ v₂ w, basis2Coord2 v₁ v₂ w], fun i => ?_, fun j => ?_⟩
    · fin_cases i
      · exact ⟨h1l, by simpa using h1r⟩
      · exact ⟨h2l, by simpa using h2r⟩
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (basis2_coord_iff v₁ v₂ hdet w _ _).mpr ⟨rfl, rfl⟩ j

private theorem mem_triangleBdryPts_basis2_iff (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : det2 (p₁ - p₀) (p₂ - p₀) ≠ 0) (z : Fin 2 → ℤ) :
    z ∈ triangleBdryPts p₀ p₁ p₂ ↔
      InBasis2ClosedTriangle (p₁ - p₀) (p₂ - p₀) (z - p₀) ∧
        ¬ InBasis2OpenTriangle (p₁ - p₀) (p₂ - p₀) (z - p₀) := by
  rw [(mem_trianglePts_iff p₀ p₁ p₂ hdet z).2, inTriangle_iff_basis2 p₀ p₁ p₂ z hdet,
    inTriangleInt_iff_basis2 p₀ p₁ p₂ z hdet]

private theorem basis2_open_diag_iff (v₁ v₂ : Fin 2 → ℤ)
    (hdet : det2 v₁ v₂ ≠ 0) (w : Fin 2 → ℤ) :
    OnBasis2OpenDiag v₁ v₂ w ↔
      ∃ c : ℚ, 0 < c ∧ c < 1 ∧ ∀ j : Fin 2, ((w - v₁) j : ℚ) = c * ((v₂ - v₁) j : ℚ) := by
  constructor
  · rintro ⟨hc1, hc2, hsum⟩
    refine ⟨basis2Coord2 v₁ v₂ w, hc2, by linarith, fun j => ?_⟩
    have hj := (basis2_coord_iff v₁ v₂ hdet w _ _).mpr ⟨rfl, rfl⟩ j
    have h1 : basis2Coord1 v₁ v₂ w = 1 - basis2Coord2 v₁ v₂ w := by linarith
    rw [h1] at hj
    simp only [Pi.sub_apply, Int.cast_sub] at hj ⊢
    linarith
  · rintro ⟨c, hc0, hc1, hweq⟩
    have hrep : ∀ j : Fin 2, (w j : ℚ) = (1 - c) * (v₁ j : ℚ) + c * (v₂ j : ℚ) := fun j => by
      have hj := hweq j
      simp only [Pi.sub_apply, Int.cast_sub] at hj
      linarith
    obtain ⟨h1, h2⟩ := (basis2_coord_iff v₁ v₂ hdet w (1 - c) c).mp hrep
    exact ⟨by linarith, h2 ▸ hc0, by linarith⟩

private theorem sub_ne_zero_of_det_ne_zero (v₁ v₂ : Fin 2 → ℤ)
    (hdet : det2 v₁ v₂ ≠ 0) : v₂ - v₁ ≠ 0 := fun h0 => by
  have h00 : v₂ 0 = v₁ 0 := sub_eq_zero.mp (congrFun h0 0)
  have h01 : v₂ 1 = v₁ 1 := sub_eq_zero.mp (congrFun h0 1)
  apply hdet
  simp only [det2, h00, h01]
  ring

/-- Shared open-diagonal lattice-point count: any finset characterizing the translated open
diagonal `OnBasis2OpenDiag v₁ v₂ (z - p₀)` has cardinality `gcd(v₂ - v₁) - 1`. -/
private theorem card_eq_openDiag_of_iff (p₀ v₁ v₂ : Fin 2 → ℤ) (hdet : det2 v₁ v₂ ≠ 0)
    (D : Finset (Fin 2 → ℤ)) (hD : ∀ z, z ∈ D ↔ OnBasis2OpenDiag v₁ v₂ (z - p₀)) :
    D.card = ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) - 1 := by
  obtain ⟨S, hS_mem, hS_card⟩ := card_lattice_segment_open (v₂ - v₁)
    (sub_ne_zero_of_det_ne_zero v₁ v₂ hdet)
  rw [← hS_card]
  refine Finset.card_bij (fun z _ => (z - p₀) - v₁)
    (fun z hz => (hS_mem _).mpr ((basis2_open_diag_iff v₁ v₂ hdet (z - p₀)).mp ((hD z).mp hz)))
    (fun _ _ _ _ h => sub_left_inj.mp (sub_left_inj.mp h))
    (fun u hu => ⟨p₀ + (v₁ + u),
      (hD _).mpr (by
        rw [add_sub_cancel_left]
        exact (basis2_open_diag_iff v₁ v₂ hdet (v₁ + u)).mpr
          (by simpa only [add_sub_cancel_left] using (hS_mem u).mp hu)),
      by rw [add_sub_cancel_left, add_sub_cancel_left]⟩)

/-- Splitting the interior of the fundamental parallelogram `Z(![p₁ - p₀, p₂ - p₀], 1)` along the
diagonal `c1 + c2 = 1` into two congruent copies of `triangleIntPts` plus the open diagonal. -/
theorem card_zonotopeRelInt_parallelogram_eq (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (zonotopeRelIntLatticePts ![p₁ - p₀, p₂ - p₀] 1).card =
      2 * (triangleIntPts p₀ p₁ p₂).card + ((p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) - 1) := by
  let v₁ := p₁ - p₀
  let v₂ := p₂ - p₀
  let Zint := zonotopeRelIntLatticePts ![v₁, v₂] 1
  have hZint_iff := mem_zonotopeRelInt_parallelogram_iff v₁ v₂ hdet
  have hTint_iff : ∀ z, z ∈ triangleIntPts p₀ p₁ p₂ ↔ InBasis2OpenTriangle v₁ v₂ (z - p₀) :=
    fun z =>
      (mem_trianglePts_iff p₀ p₁ p₂ hdet z).1.trans (inTriangleInt_iff_basis2 p₀ p₁ p₂ z hdet)
  let Zlo := Zint.filter fun w => basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w < 1
  let Zge := Zint.filter fun w => ¬ basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w < 1
  let Zeq := Zge.filter fun w => basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w = 1
  let Zhi := Zge.filter fun w => ¬ basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w = 1
  have hpart : Zint.card = Zlo.card + (Zeq.card + Zhi.card) := by
    rw [← Finset.card_filter_add_card_filter_not (s := Zint)
        (p := fun w => basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w < 1),
      ← Finset.card_filter_add_card_filter_not (s := Zge)
        (p := fun w => basis2Coord1 v₁ v₂ w + basis2Coord2 v₁ v₂ w = 1)]
  have hZlo_card : Zlo.card = (triangleIntPts p₀ p₁ p₂).card := by
    refine Finset.card_bij (fun w _ => p₀ + w)
      (fun w hw => by
        obtain ⟨hsq, hsum⟩ := Finset.mem_filter.mp hw
        have hsq' := (hZint_iff w).mp hsq
        rw [hTint_iff, add_sub_cancel_left]
        exact ⟨hsq'.coord1_pos, hsq'.coord2_pos, hsum⟩)
      (fun _ _ _ _ h => add_left_cancel h)
      (fun z hz => by
        have ht := (hTint_iff z).mp hz
        refine ⟨z - p₀, Finset.mem_filter.mpr ⟨(hZint_iff _).mpr
          ⟨ht.coord1_pos, by linarith [ht.coord2_pos, ht.sum_lt_one],
            ht.coord2_pos, by linarith [ht.coord1_pos, ht.sum_lt_one]⟩, ht.sum_lt_one⟩,
          add_sub_cancel p₀ z⟩)
  have hflip : ∀ w : Fin 2 → ℤ,
      basis2Coord1 v₁ v₂ (v₁ + v₂ - w) = 1 - basis2Coord1 v₁ v₂ w ∧
      basis2Coord2 v₁ v₂ (v₁ + v₂ - w) = 1 - basis2Coord2 v₁ v₂ w := fun w => by
    have h := (basis2_coord_iff v₁ v₂ hdet (v₁ + v₂ - w)
        (1 - basis2Coord1 v₁ v₂ w) (1 - basis2Coord2 v₁ v₂ w)).mp fun j => by
      have hj := (basis2_coord_iff v₁ v₂ hdet w _ _).mpr ⟨rfl, rfl⟩ j
      simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
      linarith
    exact ⟨h.1.symm, h.2.symm⟩
  have hflip_sq : ∀ {w : Fin 2 → ℤ}, InBasis2OpenSquare v₁ v₂ w →
      InBasis2OpenSquare v₁ v₂ (v₁ + v₂ - w) := fun {w} hsq =>
    ⟨(hflip w).1.symm ▸ sub_pos.mpr hsq.coord1_lt_one,
     (hflip w).1.symm ▸ sub_lt_self 1 hsq.coord1_pos,
     (hflip w).2.symm ▸ sub_pos.mpr hsq.coord2_lt_one,
     (hflip w).2.symm ▸ sub_lt_self 1 hsq.coord2_pos⟩
  have hZhi_card : Zhi.card = Zlo.card := by
    refine Finset.card_bij (fun w _ => v₁ + v₂ - w)
      (fun w hw => by
        obtain ⟨hge, hne⟩ := Finset.mem_filter.mp hw
        obtain ⟨hsq, hnotlt⟩ := Finset.mem_filter.mp hge
        have hgt := lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hne)
        exact Finset.mem_filter.mpr ⟨(hZint_iff _).mpr (hflip_sq ((hZint_iff w).mp hsq)),
          by linarith [(hflip w).1, (hflip w).2]⟩)
      (fun _ _ _ _ h => by simpa using congrArg (fun u => v₁ + v₂ - u) h)
      (fun w hw => by
        obtain ⟨hsq, hlt⟩ := Finset.mem_filter.mp hw
        exact ⟨v₁ + v₂ - w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨(hZint_iff _).mpr (hflip_sq ((hZint_iff w).mp hsq)),
            by linarith [(hflip w).1, (hflip w).2]⟩,
          by linarith [(hflip w).1, (hflip w).2]⟩, by simp⟩)
  have hZeq_card : Zeq.card = ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) - 1 :=
    card_eq_openDiag_of_iff 0 v₁ v₂ hdet Zeq fun w => by
      simp only [Zeq, Zge, Zint, Finset.mem_filter, hZint_iff, sub_zero]
      exact ⟨fun ⟨⟨hsq, _⟩, hsum⟩ => ⟨hsq.coord1_pos, hsq.coord2_pos, hsum⟩,
        fun hd => ⟨⟨⟨hd.coord1_pos, by linarith [hd.coord2_pos, hd.sum_eq_one],
            hd.coord2_pos, by linarith [hd.coord1_pos, hd.sum_eq_one]⟩,
          by linarith [hd.sum_eq_one]⟩, hd.sum_eq_one⟩⟩
  have hv3_eq : ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) = (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) := by
    simp only [Pi.sub_apply, v₁, v₂, sub_sub_sub_cancel_right]
  change Zint.card = _
  rw [hpart, hZhi_card, hZlo_card, hZeq_card, hv3_eq]
  omega

/-- Counting the boundary lattice points on the two closed edges meeting at `p₀`:
`|∂T \ open_diag| = gcd(p₁ - p₀) + gcd(p₂ - p₀) + 1`. -/
private theorem card_triangleBdry_sides_eq (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    ((triangleBdryPts p₀ p₁ p₂).filter fun z =>
      ¬ (0 < basis2Coord1 (p₁ - p₀) (p₂ - p₀) (z - p₀) ∧
         0 < basis2Coord2 (p₁ - p₀) (p₂ - p₀) (z - p₀))).card =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) + 1 := by
  let v₁ := p₁ - p₀
  let v₂ := p₂ - p₀
  have hv₁_ne : v₁ ≠ 0 := fun h => hdet (by
    simp [show p₁ 0 - p₀ 0 = 0 from congrFun h 0, show p₁ 1 - p₀ 1 = 0 from congrFun h 1])
  have hv₂_ne : v₂ ≠ 0 := fun h => hdet (by
    simp [show p₂ 0 - p₀ 0 = 0 from congrFun h 0, show p₂ 1 - p₀ 1 = 0 from congrFun h 1])
  obtain ⟨S1, hS1_mem, hS1_card⟩ := card_lattice_segment_closed v₁ hv₁_ne
  obtain ⟨S2, hS2_mem, hS2_card⟩ := card_lattice_segment_closed v₂ hv₂_ne
  have hseg1 : ∀ w, w ∈ S1 ↔ 0 ≤ basis2Coord1 v₁ v₂ w ∧ basis2Coord1 v₁ v₂ w ≤ 1 ∧
      basis2Coord2 v₁ v₂ w = 0 := fun w => by
    rw [hS1_mem]
    refine ⟨fun ⟨c, hc0, hc1, hw⟩ => ?_, fun ⟨h1, h2, h0⟩ => ⟨_, h1, h2, fun j => by
      have hj := (basis2_coord_iff v₁ v₂ hdet w _ _).mpr ⟨rfl, rfl⟩ j
      rwa [h0, zero_mul, add_zero] at hj⟩⟩
    obtain ⟨rfl, h0⟩ := (basis2_coord_iff v₁ v₂ hdet w c 0).mp fun j => by
      simpa using hw j
    exact ⟨hc0, hc1, h0.symm⟩
  have hseg2 : ∀ w, w ∈ S2 ↔ 0 ≤ basis2Coord2 v₁ v₂ w ∧ basis2Coord2 v₁ v₂ w ≤ 1 ∧
      basis2Coord1 v₁ v₂ w = 0 := fun w => by
    rw [hS2_mem]
    refine ⟨fun ⟨c, hc0, hc1, hw⟩ => ?_, fun ⟨h1, h2, h0⟩ => ⟨_, h1, h2, fun j => by
      have hj := (basis2_coord_iff v₁ v₂ hdet w _ _).mpr ⟨rfl, rfl⟩ j
      rwa [h0, zero_mul, zero_add] at hj⟩⟩
    obtain ⟨h0, rfl⟩ := (basis2_coord_iff v₁ v₂ hdet w 0 c).mp fun j => by
      simpa using hw j
    exact ⟨hc0, hc1, h0.symm⟩
  let B_sides := (triangleBdryPts p₀ p₁ p₂).filter fun z =>
    ¬ (0 < basis2Coord1 v₁ v₂ (z - p₀) ∧ 0 < basis2Coord2 v₁ v₂ (z - p₀))
  have hB_sides_eq : B_sides = S1.image (fun w => p₀ + w) ∪ S2.image (fun w => p₀ + w) := by
    ext z
    simp only [B_sides, Finset.mem_filter, mem_triangleBdryPts_basis2_iff p₀ p₁ p₂ hdet z,
      Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨h1, h2, hsum⟩, _⟩, hnot⟩
      have hor : basis2Coord1 v₁ v₂ (z - p₀) = 0 ∨ basis2Coord2 v₁ v₂ (z - p₀) = 0 := by
        by_contra hne
        push Not at hne
        exact hnot ⟨lt_of_le_of_ne h1 hne.1.symm, lt_of_le_of_ne h2 hne.2.symm⟩
      rcases hor with hc1 | hc2
      · exact Or.inr ⟨z - p₀, (hseg2 _).mpr ⟨h2, by linarith, hc1⟩, add_sub_cancel p₀ z⟩
      · exact Or.inl ⟨z - p₀, (hseg1 _).mpr ⟨h1, by linarith, hc2⟩, add_sub_cancel p₀ z⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · obtain ⟨h1, h2, h0⟩ := (hseg1 w).mp hw
        rw [add_sub_cancel_left]
        exact ⟨⟨⟨h1, by linarith, by linarith⟩, fun h => by linarith [h.coord2_pos]⟩,
          fun h => by linarith [h.2]⟩
      · obtain ⟨h1, h2, h0⟩ := (hseg2 w).mp hw
        rw [add_sub_cancel_left]
        exact ⟨⟨⟨by linarith, h1, by linarith⟩, fun h => by linarith [h.coord1_pos]⟩,
          fun h => by linarith [h.1]⟩
  have hinter : S1.image (fun w => p₀ + w) ∩ S2.image (fun w => p₀ + w) = {p₀} := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨w₁, hw₁, rfl⟩, ⟨w₂, hw₂, hweq⟩⟩
      have hw : w₂ = w₁ := add_left_cancel hweq
      subst hw
      have h0 : w₂ = 0 := funext fun j => by
        have hj := (basis2_coord_iff v₁ v₂ hdet w₂ _ _).mpr ⟨rfl, rfl⟩ j
        rw [((hseg2 w₂).mp hw₂).2.2, ((hseg1 w₂).mp hw₁).2.2] at hj
        exact_mod_cast (by simpa using hj : (w₂ j : ℚ) = 0)
      rw [h0, add_zero]
    · rintro rfl
      refine ⟨⟨0, (hseg1 0).mpr ?_, add_zero _⟩, ⟨0, (hseg2 0).mpr ?_, add_zero _⟩⟩ <;>
        simp [basis2Coord1, basis2Coord2, det2]
  have hinc := Finset.card_union_add_card_inter
    (S1.image fun w => p₀ + w) (S2.image fun w => p₀ + w)
  rw [← hB_sides_eq, hinter, Finset.card_singleton,
    Finset.card_image_of_injective _ (add_right_injective p₀),
    Finset.card_image_of_injective _ (add_right_injective p₀), hS1_card, hS2_card] at hinc
  change B_sides.card = (v₁ 0).gcd (v₁ 1) + (v₂ 0).gcd (v₂ 1) + 1
  omega

/-- Counting the boundary lattice points of a nondegenerate lattice triangle:
`|∂(conv{p₀, p₁, p₂}) ∩ ℤ²| = g₁ + g₂ + g₃`. -/
theorem card_triangleBdryPts_eq (p₀ p₁ p₂ : Fin 2 → ℤ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₁ 1 - p₀ 1) * (p₂ 0 - p₀ 0) ≠ 0) :
    (triangleBdryPts p₀ p₁ p₂).card =
      (p₁ 0 - p₀ 0).gcd (p₁ 1 - p₀ 1) + (p₂ 0 - p₀ 0).gcd (p₂ 1 - p₀ 1) +
        (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) := by
  let v₁ := p₁ - p₀
  let v₂ := p₂ - p₀
  have hv₃_ne : v₂ - v₁ ≠ 0 := sub_ne_zero_of_det_ne_zero v₁ v₂ hdet
  have hg₃_pos : 0 < ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) := by
    by_contra h0
    have hpair := Int.gcd_eq_zero_iff.mp (show ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) = 0 by omega)
    exact hv₃_ne (funext fun j => by fin_cases j <;> simp [hpair.1, hpair.2])
  let B := triangleBdryPts p₀ p₁ p₂
  let B_diag := B.filter fun z =>
    0 < basis2Coord1 v₁ v₂ (z - p₀) ∧ 0 < basis2Coord2 v₁ v₂ (z - p₀)
  have hB_split : B.card = B_diag.card + (B.filter fun z =>
      ¬ (0 < basis2Coord1 v₁ v₂ (z - p₀) ∧ 0 < basis2Coord2 v₁ v₂ (z - p₀))).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hB_diag_card : B_diag.card = ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) - 1 :=
    card_eq_openDiag_of_iff p₀ v₁ v₂ hdet B_diag fun z => by
      simp only [B_diag, B, Finset.mem_filter, mem_triangleBdryPts_basis2_iff p₀ p₁ p₂ hdet z]
      refine ⟨fun ⟨⟨hcl, hnotInt⟩, hc1, hc2⟩ => ⟨hc1, hc2, ?_⟩,
        fun hd => ⟨⟨⟨hd.coord1_pos.le, hd.coord2_pos.le, hd.sum_eq_one.le⟩,
          fun h => by linarith [h.sum_lt_one, hd.sum_eq_one]⟩, hd.coord1_pos, hd.coord2_pos⟩⟩
      have hnotlt : ¬ basis2Coord1 v₁ v₂ (z - p₀) + basis2Coord2 v₁ v₂ (z - p₀) < 1 :=
        fun hlt => hnotInt ⟨hc1, hc2, hlt⟩
      linarith [hcl.sum_le_one]
  have hB_sides_card := card_triangleBdry_sides_eq p₀ p₁ p₂ hdet
  have hv3_eq : ((v₂ - v₁) 0).gcd ((v₂ - v₁) 1) = (p₂ 0 - p₁ 0).gcd (p₂ 1 - p₁ 1) := by
    simp only [Pi.sub_apply, v₁, v₂, sub_sub_sub_cancel_right]
  change B.card = _
  rw [hB_split, hB_diag_card, hB_sides_card, hv3_eq]
  rw [hv3_eq] at hg₃_pos
  omega

end TriangleDecomposition

end Cslib.Combinatorics.OrderedFieldConvexity
