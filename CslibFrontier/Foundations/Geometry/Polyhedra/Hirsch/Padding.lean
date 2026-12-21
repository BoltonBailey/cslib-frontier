/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.RationalHPolytope
import CslibFrontier.Tactic.LinarithCast

/-!
# Padding polytopes: regular rational polygons and simplices

Constructs explicit regular rational H-polytopes of prescribed low dimension and facet count, used
to adjust the dimension and facet count of a seed polytope via products:

* `Cslib.Polyhedra.Hirsch.polygon`: for every `sides ≥ 3`, a regular rational `2`-polytope with
  `sides` facets (tangent lines to a parabola capped from above).
* `Cslib.Polyhedra.Hirsch.simplex`: for every `size ≥ 1`, a regular rational `size`-polytope with
  `size + 1` facets (the standard simplex `{x ≥ 0 | ∑ xᵢ ≤ 1}`).

## Main results

* `Cslib.Polyhedra.Hirsch.polygon`: regular rational `2`-polytopes with any `sides ≥ 3` facets.
* `Cslib.Polyhedra.Hirsch.simplex`: regular rational `size`-polytopes with `size + 1` facets.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Padding` of [OpenAI2026Hirsch] (source revision `3344da5`).
Internal `Polygon.*` and `Simplex.*` construction details are kept `private`, exposing only
`polygon` and `simplex`.

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch

private def polygonSlope {count : ℕ} (idx : Fin count) : ℝ := 2 * idx.val - 1

private def polygonCap (count : ℕ) : ℝ := (2 * (count : ℝ)) ^ 2 + 1

private def polygonSystem (count : ℕ) : InequalitySystem (ℝ × ℝ) (Option (Fin count)) where
  normal
    | none => -LinearMap.snd ℝ ℝ ℝ
    | some idx => LinearMap.snd ℝ ℝ ℝ - polygonSlope idx • LinearMap.fst ℝ ℝ ℝ
  rhs
    | none => -polygonCap count
    | some idx => -(polygonSlope idx) ^ 2

private theorem polygonSystem_normal_some {count : ℕ} (idx : Fin count) (p : ℝ × ℝ) :
    (polygonSystem count).normal (some idx) p = p.2 - polygonSlope idx * p.1 := rfl

private theorem polygonSystem_rhs_some {count : ℕ} (idx : Fin count) :
    (polygonSystem count).rhs (some idx) = -polygonSlope idx ^ 2 := rfl

private theorem polygonSlope_inj {count : ℕ} :
    Function.Injective (polygonSlope (count := count)) := by
  intro first last he
  unfold polygonSlope at he
  exact Fin.ext (by exact_mod_cast (show (first.val : ℝ) = last.val by linarith))

private theorem polygonSlope_ne_zero {count : ℕ} (idx : Fin count) : polygonSlope idx ≠ 0 :=
  fun he => absurd (by exact_mod_cast sub_eq_zero.mp he : 2 * idx.val = 1) (by omega)

private theorem polygonSlope_sq_lt_cap {count : ℕ} (idx : Fin count) :
    polygonSlope idx ^ 2 < polygonCap count := by
  unfold polygonSlope polygonCap
  cast_nlinarith [idx.isLt]

private theorem polygonSystem_used (count : ℕ) : (polygonSystem count).used = univ := by
  refine eq_univ_of_forall fun | none => ?_ | some idx => ?_
  · refine ⟨(0, polygonCap count), fun | none => le_rfl | some idx => ?_, rfl⟩
    rw [polygonSystem_rhs_some, polygonSystem_normal_some]
    nlinarith [polygonSlope_sq_lt_cap idx]
  · refine ⟨(2 * polygonSlope idx, polygonSlope idx ^ 2), fun
      | none => by
        simpa only [polygonSystem, LinearMap.neg_apply, LinearMap.snd_apply, neg_le_neg_iff] using
          (polygonSlope_sq_lt_cap idx).le
      | some other => ?_, ?_⟩
    · rw [polygonSystem_rhs_some, polygonSystem_normal_some]
      nlinarith [sq_nonneg (polygonSlope other - polygonSlope idx)]
    · simp only [InequalitySystem.active, mem_ofPred_eq, polygonSystem_normal_some,
        polygonSystem_rhs_some]
      ring

private theorem polygonSystem_compact {count : ℕ} (hc : 2 ≤ count) :
    IsCompact (polygonSystem count).body :=
  let bound := polygonCap count + 1
  (isCompact_Icc (a := (-bound, -bound)) (b := (bound, bound))).of_isClosed_subset
    (polygonSystem count).isClosed_body fun point hp => by
      have hl := hp (some ⟨0, by omega⟩)
      have hr := hp (some ⟨1, by omega⟩)
      have ht : -polygonCap count ≤ -point.2 := hp none
      simp only [polygonSystem_normal_some, polygonSystem_rhs_some, polygonSlope,
        Nat.cast_zero, Nat.cast_one] at hl hr
      have hn : 0 ≤ polygonCap count := add_nonneg (sq_nonneg _) zero_le_one
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem polygonSystem_intersection {count : ℕ} {point : ℝ × ℝ} {first last : Fin count}
    (hne : first ≠ last) (hf : some first ∈ (polygonSystem count).active point)
    (hl : some last ∈ (polygonSystem count).active point) :
    point.1 = polygonSlope first + polygonSlope last ∧ point.2 < polygonCap count := by
  simp only [InequalitySystem.active, mem_ofPred_eq, polygonSystem_normal_some,
    polygonSystem_rhs_some] at hf hl
  have hx : point.1 = polygonSlope first + polygonSlope last := sub_eq_zero.mp <|
    (mul_eq_zero.mp (by linarith : (polygonSlope first - polygonSlope last) *
      (point.1 - (polygonSlope first + polygonSlope last)) = 0)).resolve_left
      (sub_ne_zero.mpr (polygonSlope_inj.ne hne))
  rw [hx] at hf
  exact ⟨hx, by
    nlinarith [polygonSlope_sq_lt_cap first, polygonSlope_sq_lt_cap last,
      sq_nonneg (polygonSlope first - polygonSlope last)]⟩

private theorem polygonSystem_isRegular (count : ℕ) : (polygonSystem count).IsRegular := by
  intro point _ values
  by_cases h0 : ∀ idx, some idx ∉ (polygonSystem count).active point
  · exact ⟨(0, -values none), fun | none, _ => neg_neg _ | some idx, hh => (h0 idx hh).elim⟩
  push Not at h0
  obtain ⟨first, hf⟩ := h0
  by_cases h1 : ∀ last ≠ first, some last ∉ (polygonSystem count).active point
  · refine ⟨((-values none - values (some first)) / polygonSlope first, -values none), fun
      | none, _ => neg_neg _
      | some idx, hh => ?_⟩
    obtain rfl : first = idx := (by_contra fun hn => h1 idx hn hh).symm
    rw [polygonSystem_normal_some, mul_div_cancel₀ _ (polygonSlope_ne_zero first)]
    ring
  push Not at h1
  obtain ⟨last, hne, hl⟩ := h1
  obtain ⟨hx, hy⟩ := polygonSystem_intersection hne hl hf
  let dx := (values (some first) - values (some last)) / (polygonSlope last - polygonSlope first)
  have hd : (polygonSlope last - polygonSlope first) * dx = _ :=
    mul_div_cancel₀ _ (sub_ne_zero.mpr (polygonSlope_inj.ne hne))
  refine ⟨(dx, values (some first) + polygonSlope first * dx), fun
    | none, hh => (hy.ne (neg_inj.mp hh)).elim
    | some idx, hh => ?_⟩
  rw [polygonSystem_normal_some]
  by_cases he : idx = first
  · rw [he, add_sub_cancel_right]
  have hh' := (polygonSystem_intersection he hh hf).1
  rw [polygonSlope_inj (by linarith : polygonSlope idx = polygonSlope last)]
  linarith

/-- For every `sides ≥ 3`, there is a regular rational `2`-polytope with `sides` facets. -/
theorem polygon (sides : ℕ) (hs : 3 ≤ sides) :
    ∃ poly : RationalHPolytope,
      poly.sys.IsRegular ∧ poly.dimension = 2 ∧ poly.facetCount = sides := by
  let poly : RationalHPolytope :=
    { Space := ℝ × ℝ, Coord := Unit ⊕ Unit
      basis := (Basis.singleton Unit ℝ).prod (Basis.singleton Unit ℝ)
      Row := Option (Fin (sides - 1)), sys := polygonSystem (sides - 1)
      rationalNormal := fun
        | none, .inl _ => ⟨0, by simp [polygonSystem]⟩
        | none, .inr _ => ⟨-1, by simp [polygonSystem]⟩
        | some idx, .inl _ => ⟨-(2 * idx.val - 1), by simp [polygonSystem, polygonSlope]⟩
        | some _, .inr _ => ⟨1, by simp [polygonSystem]⟩
      rationalRhs := fun
        | none => ⟨-((2 * ((sides - 1 : ℕ) : ℚ)) ^ 2 + 1), by simp [polygonSystem, polygonCap]⟩
        | some idx => ⟨-(2 * (idx.val : ℚ) - 1) ^ 2, by simp [polygonSystem, polygonSlope]⟩
      compact := polygonSystem_compact (by omega)
      nonempty := by
        obtain ⟨p, hp, _⟩ := (polygonSystem_used (sides - 1)).symm ▸ mem_univ none
        exact ⟨p, hp⟩ }
  have reg : poly.sys.IsRegular := polygonSystem_isRegular (sides - 1)
  refine ⟨poly, reg, ?_, ?_⟩
  · rw [RationalHPolytope.dimension, reg.dim_body poly.nonempty]
    exact (by simp : finrank ℝ (ℝ × ℝ) = 2)
  · rw [RationalHPolytope.facetCount, reg.ncard_facets]
    exact (by simp [polygonSystem_used, Nat.sub_add_cancel (show 1 ≤ sides by omega)] :
      (polygonSystem (sides - 1)).used.ncard = sides)

private def simplexTotal (size : ℕ) : (Fin size → ℝ) →ₗ[ℝ] ℝ :=
  ∑ idx, LinearMap.proj idx

private theorem simplexTotal_apply {size : ℕ} (point : Fin size → ℝ) :
    simplexTotal size point = ∑ idx, point idx := by
  simp [simplexTotal, LinearMap.sum_apply]

private def simplexSystem (size : ℕ) : InequalitySystem (Fin size → ℝ) (Option (Fin size)) where
  normal
    | none => -simplexTotal size
    | some idx => LinearMap.proj idx
  rhs
    | none => -1
    | some _ => 0

private theorem simplexSystem_zero_mem (size : ℕ) : 0 ∈ (simplexSystem size).body := by
  rintro (_ | idx) <;> simp [simplexSystem, simplexTotal_apply]

private theorem simplexSystem_compact (size : ℕ) : IsCompact (simplexSystem size).body :=
  (isCompact_Icc (a := (0 : Fin size → ℝ)) (b := 1)).of_isClosed_subset
    (simplexSystem size).isClosed_body fun point hp =>
      have hn : ∀ idx, 0 ≤ point idx := fun idx => hp (some idx)
      have hu : ∑ idx, point idx ≤ 1 := by simpa [simplexSystem, simplexTotal_apply] using hp none
      ⟨hn, fun idx =>
        (Finset.single_le_sum (fun other _ => hn other) (Finset.mem_univ idx)).trans hu⟩

private theorem simplexSystem_used {size : ℕ} (hs : 0 < size) :
    (simplexSystem size).used = univ := by
  refine eq_univ_of_forall fun | none => ?_ | some _ => ⟨0, simplexSystem_zero_mem size, rfl⟩
  refine ⟨Pi.single ⟨0, hs⟩ 1, fun
    | none => by simp [simplexSystem, simplexTotal_apply]
    | some idx => ?_, by simp [InequalitySystem.active, simplexSystem, simplexTotal_apply]⟩
  simp only [simplexSystem, LinearMap.proj_apply, Pi.single_apply]
  split <;> norm_num

private theorem simplexSystem_isRegular (size : ℕ) : (simplexSystem size).IsRegular := by
  intro point _ values
  let base := fun idx => values (some idx)
  by_cases ht : none ∉ (simplexSystem size).active point
  · exact ⟨base, fun | none, hh => (ht hh).elim | some _, _ => rfl⟩
  obtain ⟨idx, hi⟩ : ∃ idx, point idx ≠ 0 := by
    by_contra! hn
    exact ht (by simp [InequalitySystem.active, simplexSystem, simplexTotal_apply, hn])
  refine ⟨base + Pi.single idx (-values none - simplexTotal size base), fun
    | none, _ => by simp [simplexSystem, map_add, simplexTotal_apply]
    | some other, hh => by
      simp [simplexSystem, base, show other ≠ idx from fun h => hi (h ▸ hh)]⟩

/-- For every `size ≥ 1`, there is a regular rational `size`-polytope with `size + 1` facets. -/
theorem simplex (size : ℕ) (hs : 0 < size) :
    ∃ poly : RationalHPolytope,
      poly.sys.IsRegular ∧ poly.dimension = size ∧ poly.facetCount = size + 1 := by
  let poly : RationalHPolytope :=
    { Space := Fin size → ℝ, Coord := Fin size, basis := Pi.basisFun ℝ _
      Row := Option (Fin size), sys := simplexSystem size
      rationalNormal := fun
        | none, _ => ⟨-1, by simp [simplexSystem, simplexTotal_apply, Pi.basisFun_apply]⟩
        | some idx, coord => if he : idx = coord then
            ⟨1, by simp [simplexSystem, Pi.basisFun_apply, he]⟩
          else
            ⟨0, by simp [simplexSystem, Pi.basisFun_apply, he]⟩
      rationalRhs := fun
        | none => ⟨-1, by simp [simplexSystem]⟩
        | some _ => ⟨0, by simp [simplexSystem]⟩
      compact := simplexSystem_compact size
      nonempty := ⟨0, simplexSystem_zero_mem size⟩ }
  have reg : poly.sys.IsRegular := simplexSystem_isRegular size
  refine ⟨poly, reg, ?_, ?_⟩
  · rw [RationalHPolytope.dimension, reg.dim_body poly.nonempty]
    exact (by simp : finrank ℝ (Fin size → ℝ) = size)
  · rw [RationalHPolytope.facetCount, reg.ncard_facets]
    exact (by simp [simplexSystem_used hs] : (simplexSystem size).used.ncard = size + 1)

end Cslib.Polyhedra.Hirsch
