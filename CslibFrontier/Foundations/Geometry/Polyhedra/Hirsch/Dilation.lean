/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.StateVertex

/-!
# Dilation and masked cut expansion for layer states

Develops the masked cut expansion `Expanded` and positive-part rescaling `scaled` of
[OpenAI2026Hirsch]. Replacing arbitrary subsets of cut coordinates by a ceiling `M` allows a vector
`z` with slightly negative entries to satisfy every masked cut iff its dilated nonnegative part
`scaled M z` lies in `(region cuts).body`, while transferring pinning conditions to `scaled M z`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.replace`: overwrites coordinates of a cut vector `c` selected by a
  Boolean `mask` with the upper bound `M`.
* `Cslib.Polyhedra.Hirsch.Layer.dilation`: scaling factor `1 + M * ∑ l, max (-z l) 0` measuring
  the negative-part mass of `z`.
* `Cslib.Polyhedra.Hirsch.Layer.scaled`: nonnegative vector `l ↦ max (z l) 0 / dilation M z`.
* `Cslib.Polyhedra.Hirsch.Layer.Expanded`: predicate asserting `1 ≤ dot (replace M c mask) z` for
  every cut `c ∈ cuts` and every coordinate mask.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.dilation_one`, `Cslib.Polyhedra.Hirsch.Layer.dilation_two`:
  lower and upper bounds `1 ≤ dilation M z ≤ 2` when negative entries are bounded by `g`.
* `Cslib.Polyhedra.Hirsch.Layer.scaled_eq`, `Cslib.Polyhedra.Hirsch.Layer.scaled_nonneg`,
  `Cslib.Polyhedra.Hirsch.Layer.scaled_large`, `Cslib.Polyhedra.Hirsch.Layer.scaled_small`:
  algebraic and comparison bounds relating coordinates of `scaled M z` to those of `z`.
* `Cslib.Polyhedra.Hirsch.Layer.expanded_iff`: equivalence between `Expanded cuts M z` and
  `scaled M z ∈ (region cuts).body` when cuts are bounded above by `M`.
* `Cslib.Polyhedra.Hirsch.Layer.expanded_pinned`: transfers a masked-cut pinning property at `z`
  to `Pinned cuts (scaled M z) tol`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Dilation` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Layer

variable {V : ℕ}

/-- Coordinatewise replacement of `c l` with `M` wherever `mask l = true`. -/
def replace (M : ℝ) (c : Values V) (mask : Fin V → Bool) : Values V :=
  fun l => if mask l then M else c l

/-- Dilation factor `1 + M * ∑ l, max (-z l) 0` induced by the negative coordinates of `z`. -/
def dilation (M : ℝ) (z : Values V) := 1 + M * ∑ l, max (-z l) 0

/-- Nonnegative rescaling `l ↦ max (z l) 0 / dilation M z` of `z`. -/
def scaled (M : ℝ) (z : Values V) : Values V := fun l => max (z l) 0 / dilation M z

/-- Satisfaction of `1 ≤ dot (replace M c mask) z` for every cut `c ∈ cuts` and every mask. -/
def Expanded (cuts : Finset (Values V)) (M : ℝ) (z : Values V) : Prop :=
  ∀ c ∈ cuts, ∀ mask, 1 ≤ dot (replace M c mask) z

variable {M : ℝ} {c z : Values V}

/-- For `0 ≤ M`, the dilation factor is always at least `1`. -/
theorem dilation_one (hm : 0 ≤ M) (z : Values V) : 1 ≤ dilation M z := by
  unfold dilation
  exact le_add_of_nonneg_right (mul_nonneg hm (Finset.sum_nonneg fun _ _ => le_max_right ..))

/-- If every coordinate of `z` is at least `-g` and `M * (V * g) ≤ 1`, then `dilation M z ≤ 2`. -/
theorem dilation_two (hm : 0 ≤ M) {g : ℝ} (hg : 0 ≤ g) (hz : ∀ l, -g ≤ z l)
    (hh : M * (V * g) ≤ 1) : dilation M z ≤ 2 := by
  have hs : ∑ l, max (-z l) 0 ≤ V * g := by
    calc
      _ ≤ ∑ _ : Fin V, g := Finset.sum_le_sum fun l _ => max_le (neg_le.mp (hz l)) hg
      _ = _ := by simp
  unfold dilation
  linarith [mul_le_mul_of_nonneg_left hs hm]

/-- Multiplying `scaled M z l` by `dilation M z` recovers `max (z l) 0`. -/
theorem scaled_eq (hm : 0 ≤ M) (z : Values V) (l : Fin V) :
    scaled M z l * dilation M z = max (z l) 0 :=
  div_mul_cancel₀ _ (zero_lt_one.trans_le (dilation_one hm z)).ne'

/-- Every coordinate of `scaled M z` is nonnegative when `0 ≤ M`. -/
theorem scaled_nonneg (hm : 0 ≤ M) (z : Values V) (l : Fin V) : 0 ≤ scaled M z l :=
  div_nonneg (le_max_right ..) (zero_le_one.trans (dilation_one hm z))

/-- A nonnegative lower bound `a < scaled M z l` implies `a < z l`. -/
theorem scaled_large (hm : 0 ≤ M) {l : Fin V} {a : ℝ} (ha : 0 ≤ a) (hh : a < scaled M z l) :
    a < z l := by
  have := le_mul_of_one_le_right (scaled_nonneg hm z l) (dilation_one hm z)
  rw [scaled_eq hm] at this
  exact (lt_max_iff.mp (hh.trans_le this)).resolve_right ha.not_gt

/-- When `dilation M z ≤ 2`, an upper bound `scaled M z l < a / 2` implies `z l < a`. -/
theorem scaled_small (hm : 0 ≤ M) (hd : dilation M z ≤ 2) {l : Fin V} {a : ℝ}
    (hh : scaled M z l < a / 2) : z l < a := by
  have := mul_le_mul_of_nonneg_left hd (scaled_nonneg hm z l)
  rw [scaled_eq hm] at this
  linarith [le_max_left (z l) 0]

/-- Minimum coordinatewise contribution `c l * max (z l) 0 - M * max (-z l) 0` over all masks. -/
private def minimum (M : ℝ) (c z : Values V) (l : Fin V) := c l * max (z l) 0 - M * max (-z l) 0

/-- Expresses the sum of minimum masked terms via `dot c (scaled M z)` and `dilation M z`. -/
private theorem sum_minimum (hm : 0 ≤ M) (c z : Values V) :
    ∑ l, minimum M c z l = (dot c (scaled M z) - 1) * dilation M z + 1 := by
  have he : dot c (scaled M z) * dilation M z = ∑ l, c l * max (z l) 0 := by
    change (∑ l, c l * scaled M z l) * _ = _
    rw [Finset.sum_mul]
    simp only [mul_assoc, scaled_eq hm]
  rw [sub_mul, he, one_mul]
  simp only [minimum, dilation, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

/-- Every masked coordinate product `replace M c mask l * z l` is bounded below by
`minimum M c z l` when `c l ≤ M`. -/
private theorem minimum_le (hc : ∀ l, c l ≤ M) (mask : Fin V → Bool) (l : Fin V) :
    minimum M c z l ≤ replace M c mask l * z l := by
  unfold minimum replace
  rcases le_total 0 (z l) with hh | hh
  · rw [max_eq_left hh, max_eq_right (neg_nonpos.mpr hh), mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (by split <;> simp [hc]) hh
  · rw [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), mul_zero, zero_sub, mul_neg, neg_neg]
    exact mul_le_mul_of_nonpos_right (by split <;> simp [hc]) hh

/-- The sign mask `l ↦ decide (z l < 0)` attains `∑ l, minimum M c z l`. -/
private theorem minimum_attained (M : ℝ) (c z : Values V) :
    ∃ mask, dot (replace M c mask) z = ∑ l, minimum M c z l := by
  refine ⟨fun l => decide (z l < 0), ?_⟩
  change (∑ l, replace M c _ l * z l) = _
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hh : z l < 0
  · simp [replace, minimum, hh, hh.le]
  · simp [replace, minimum, hh, le_of_not_gt hh]

/-- For cuts bounded above by `M ≥ 0`, `Expanded cuts M z` holds iff
`scaled M z ∈ (region cuts).body`. -/
theorem expanded_iff {cuts : Finset (Values V)} (hm : 0 ≤ M) (hc : ∀ c ∈ cuts, ∀ l, c l ≤ M) :
    Expanded cuts M z ↔ scaled M z ∈ (region cuts).body := by
  have hd := zero_lt_one.trans_le (dilation_one hm z)
  rw [mem_region]
  constructor
  · intro hh
    refine ⟨scaled_nonneg hm z, fun c h => ?_⟩
    obtain ⟨mask, he⟩ := minimum_attained M c z
    have hv := hh c h mask
    rw [he, sum_minimum hm] at hv
    nlinarith
  · intro hh c h mask
    have hs : ∑ l, minimum M c z l ≤ dot (replace M c mask) z :=
      Finset.sum_le_sum fun l _ => minimum_le (hc c h) mask l
    rw [sum_minimum hm] at hs
    nlinarith [hh.2 c h]

/-- If a masked cut is tight at `z` while `1 ≤ dot c (scaled M z)`, then `dot c (scaled M z) = 1`
and the mask agrees with `c` on every strictly positive coordinate of `z`. -/
private theorem active_replacement (hm : 0 ≤ M) (hc : ∀ l, c l ≤ M) (mask : Fin V → Bool)
    (hv : 1 ≤ dot c (scaled M z)) (ha : dot (replace M c mask) z = 1) :
    dot c (scaled M z) = 1 ∧ ∀ l, 0 < z l → replace M c mask l = c l := by
  have hs : ∑ l, minimum M c z l ≤ dot (replace M c mask) z :=
    Finset.sum_le_sum fun l _ => minimum_le hc mask l
  have hd := dilation_one hm z
  rw [sum_minimum hm, ha] at hs
  have he : dot c (scaled M z) = 1 := by nlinarith
  refine ⟨he, fun l hl => ?_⟩
  have eqn : ∑ l, minimum M c z l = ∑ l, replace M c mask l * z l := by
    rw [sum_minimum hm, he, sub_self, zero_mul, zero_add]
    exact ha.symm
  have ht :=
    (Finset.sum_eq_sum_iff_of_le (fun l _ => minimum_le hc mask l)).mp eqn l (Finset.mem_univ _)
  simp only [minimum, max_eq_left hl.le, max_eq_right (neg_nonpos.mpr hl.le), mul_zero,
    sub_zero] at ht
  exact mul_right_cancel₀ hl.ne' ht.symm

/-- Transfers a masked-cut pinning condition at an expanded vector `z` to
`Pinned cuts (scaled M z) tol`. -/
theorem expanded_pinned {cuts : Finset (Values V)} (hm : 0 ≤ M) (hc : ∀ c ∈ cuts, ∀ l, c l ≤ M)
    (hz : Expanded cuts M z) {tol : ℝ} (ht : 0 ≤ tol)
    (pin : ∀ dir : Values V, (∀ l, z l ≤ tol → dir l = 0) →
      (∀ c ∈ cuts, ∀ mask, dot (replace M c mask) z = 1 → dot (replace M c mask) dir = 0) →
      dir = 0) : Pinned cuts (scaled M z) tol := by
  intro dir hs ha
  have small : ∀ l, z l ≤ tol → dir l = 0 := fun l hl =>
    hs l (le_of_not_gt fun hh => hl.not_gt (scaled_large hm ht hh))
  apply pin dir small
  intro c hh mask he
  have hv := (mem_region.mp ((expanded_iff hm hc).mp hz)).2 c hh
  obtain ⟨he, hr⟩ := active_replacement hm (hc c hh) mask hv he
  rw [← ha c hh he]
  change (∑ l, replace M c mask l * dir l) = ∑ l, c l * dir l
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : 0 < z l
  · rw [hr l hl]
  · rw [small l ((le_of_not_gt hl).trans ht), mul_zero, mul_zero]

end Cslib.Polyhedra.Hirsch.Layer
