/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.Analysis.InnerProductSpace.Basic

import CslibFrontier.Foundations.Analysis.Lattice.Dual

/-!
# Covering radius of a lattice

For a `ℤ`-submodule `L` of a normed additive commutative group `E` (in particular, a real
normed space), the *covering radius* `μ(L)` (`Cslib.ForMathlib.ZLattice.coveringRadius`) is the
supremum of the distances `Metric.infDist u (L : Set E)` over `u : E`
([Banaszczyk1993], Introduction, pp. 625–626).

When `E` is finite-dimensional and `L` is a full-rank discrete lattice
(`[DiscreteTopology L] [IsZLattice ℝ L]`), the periodic continuous function `u ↦ d(u, L)` has
compact nonempty range (`IsZLattice.isCompact_range_of_periodic`), so `μ(L)` is finite, bounds
`Metric.infDist u (L : Set E)` for every `u`, and is attained by some `u : E`
(`coveringRadius_le_iff`, `exists_infDist_eq_coveringRadius`). Moreover `μ(L)` is positive in
positive dimension (`coveringRadius_pos`), antitone in the lattice (`coveringRadius_anti`), scales
homogeneously (`coveringRadius_smul`), and satisfies `λ₁(L) / 2 ≤ μ(L) ≤ (n / 2) λ_n(L)`
(`half_mul_minimum_le_coveringRadius`, `coveringRadius_le_half_finrank_mul_successiveMinimum`), with
exact equality `μ(L) = λ₁(L) / 2` in dimension `1`
(`coveringRadius_eq_half_mul_minimum_of_finrank_eq_one`) and the reduced-pair upper bound
`μ(L) ≤ ‖w_perp‖ / √2` in dimension `2` (`coveringRadius_le_div_sqrt_two_of_finrank_eq_two`;
sharpness is not separately proved here).

## Main definitions

* `Cslib.ForMathlib.ZLattice.coveringRadius`: the covering radius `μ(L)` of a `ℤ`-submodule.

## Main results

* `Cslib.ForMathlib.ZLattice.infDist_le_coveringRadius` and
  `Cslib.ForMathlib.ZLattice.coveringRadius_le_iff`: upper bound characterization for full-rank
  discrete lattices.
* `Cslib.ForMathlib.ZLattice.exists_infDist_eq_coveringRadius`: attainment of `μ(L)`.
* `Cslib.ForMathlib.ZLattice.lt_coveringRadius_iff`: existence of a point at distance strictly
  above `r < μ(L)`.
* `Cslib.ForMathlib.ZLattice.coveringRadius_anti`: antitonicity `L₁ ≤ L₂ → μ(L₂) ≤ μ(L₁)`.
* `Cslib.ForMathlib.ZLattice.coveringRadius_pos`: strict positivity in positive dimension.
* `Cslib.ForMathlib.ZLattice.coveringRadius_smul`: scaling `μ(c • L) = |c| * μ(L)` for `c ≠ 0`.
* `Cslib.ForMathlib.ZLattice.half_mul_minimum_le_coveringRadius` and
  `Cslib.ForMathlib.ZLattice.coveringRadius_le_half_finrank_mul_successiveMinimum`: comparison with
  the first and last successive minima.
* `Cslib.ForMathlib.ZLattice.coveringRadius_eq_half_mul_minimum_of_finrank_eq_one`: exact formula
  `μ(L) = λ₁(L) / 2` in dimension `1`.
* `Cslib.ForMathlib.ZLattice.coveringRadius_le_div_sqrt_two_of_finrank_eq_two`: dimension-`2`
  Lagrange-reduced pair upper bound `μ(L) ≤ ‖w_perp‖ / √2`.

## References

* [W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*][Banaszczyk1993], *Mathematische Annalen* 296(4), 625–635, 1993 (pp. 625–626).
-/

public section

noncomputable section

open Module Metric
open scoped Pointwise RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

section Basic

variable {E : Type*} [NormedAddCommGroup E]

/-- The covering radius `μ(L)` of a `ℤ`-submodule `L` of a normed additive commutative group `E`:
the supremum of `Metric.infDist u (L : Set E)` over `u : E`. When `L` does not span `E` over `ℝ`
in a nontrivial finite-dimensional real normed space, the distances are unbounded above and `sSup`
takes the default real value `0`; the results below assume `[DiscreteTopology L] [IsZLattice ℝ L]`
where boundedness is needed. -/
def coveringRadius (L : Submodule ℤ E) : ℝ :=
  sSup (Set.range fun u : E ↦ Metric.infDist u (L : Set E))

/-- The covering radius is always nonnegative. -/
theorem coveringRadius_nonneg (L : Submodule ℤ E) : 0 ≤ coveringRadius L :=
  Real.sSup_nonneg (Set.forall_mem_range.mpr fun _ ↦ Metric.infDist_nonneg)

/-- In dimension zero (`Subsingleton E`), the covering radius is `0`. -/
theorem coveringRadius_eq_zero_of_subsingleton [Subsingleton E] (L : Submodule ℤ E) :
    coveringRadius L = 0 := by
  have hfun : (fun u : E ↦ Metric.infDist u (L : Set E)) = fun _ ↦ 0 := funext fun u ↦ by
    rw [Subsingleton.elim u 0, Metric.infDist_zero_of_mem L.zero_mem]
  rw [coveringRadius, hfun, Set.range_const, csSup_singleton]

/-- Any uniform upper bound on `Metric.infDist u (L : Set E)` bounds `coveringRadius L`. -/
theorem coveringRadius_le_of_forall_infDist_le (L : Submodule ℤ E) {r : ℝ}
    (h : ∀ u : E, Metric.infDist u (L : Set E) ≤ r) : coveringRadius L ≤ r :=
  csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr h)

end Basic

section FullRank

private theorem infDist_add_mem {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (z : E) {w : E} (hw : w ∈ L) :
    Metric.infDist (z + w) (L : Set E) = Metric.infDist z (L : Set E) := by
  have hne : (L : Set E).Nonempty := ⟨0, L.zero_mem⟩
  refine le_antisymm ((Metric.le_infDist hne).mpr fun v hv ↦ ?_)
    ((Metric.le_infDist hne).mpr fun v hv ↦ ?_)
  · refine (Metric.infDist_le_dist_of_mem (L.add_mem hv hw)).trans_eq ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
  · refine (Metric.infDist_le_dist_of_mem (L.sub_mem hv hw)).trans_eq ?_
    rw [dist_eq_norm, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isCompact_range_infDist (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    IsCompact (Set.range fun u : E ↦ Metric.infDist u (L : Set E)) :=
  IsZLattice.isCompact_range_of_periodic L _ (Metric.continuous_infDist_pt _)
    fun z _ hw ↦ infDist_add_mem L z hw

/-- Every vector's distance to a full-rank discrete lattice is at most its covering radius. -/
theorem infDist_le_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (u : E) : Metric.infDist u (L : Set E) ≤ coveringRadius L :=
  le_csSup (isCompact_range_infDist L).bddAbove (Set.mem_range_self u)

/-- A full-rank discrete lattice has covering radius at most `r` iff every vector lies within
distance `r` of the lattice. -/
theorem coveringRadius_le_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {r : ℝ} :
    coveringRadius L ≤ r ↔ ∀ u : E, Metric.infDist u (L : Set E) ≤ r :=
  ⟨fun h u ↦ (infDist_le_coveringRadius L u).trans h, coveringRadius_le_of_forall_infDist_le L⟩

/-- The covering radius of a full-rank discrete lattice is attained at some point of `E`. -/
theorem exists_infDist_eq_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ u : E, Metric.infDist u (L : Set E) = coveringRadius L :=
  (isCompact_range_infDist L).sSup_mem (Set.range_nonempty _)

/-- A real `r` is strictly below `coveringRadius L` iff some vector lies at distance strictly
greater than `r` from `L`. -/
theorem lt_coveringRadius_iff (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {r : ℝ} :
    r < coveringRadius L ↔ ∃ u : E, r < Metric.infDist u (L : Set E) := by
  simp only [← not_le, coveringRadius_le_iff, not_forall]

/-- A larger `ℤ`-submodule has smaller or equal covering radius. -/
theorem coveringRadius_anti {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (h : L₁ ≤ L₂) : coveringRadius L₂ ≤ coveringRadius L₁ :=
  coveringRadius_le_of_forall_infDist_le L₂ fun u ↦
    (Metric.infDist_le_infDist_of_subset h ⟨0, L₁.zero_mem⟩).trans (infDist_le_coveringRadius L₁ u)

end FullRank

section Scaling

/-- Scaling a `ℤ`-submodule by a nonzero real scalar `c` scales its covering radius by `|c|`. -/
theorem coveringRadius_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    coveringRadius (c • L) = |c| * coveringRadius L := by
  have hsurj : Function.Surjective (c • · : E → E) := fun w ↦ ⟨c⁻¹ • w, smul_inv_smul₀ hc w⟩
  have hset : (Set.range fun w : E ↦ Metric.infDist w ((c • L : Submodule ℤ E) : Set E)) =
      |c| • (Set.range fun u : E ↦ Metric.infDist u (L : Set E)) := by
    rw [← hsurj.range_comp, ← Set.image_smul, ← Set.range_comp]
    simp only [Function.comp_def, Submodule.coe_pointwise_smul, infDist_smul₀,
      Real.norm_eq_abs, smul_eq_mul]
  rw [coveringRadius, coveringRadius, hset, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul]

end Scaling

section MinimaComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Half the first minimum lower-bounds the covering radius of any full-rank discrete lattice:
`λ₁(L) / 2 ≤ μ(L)`. -/
theorem half_mul_minimum_le_coveringRadius (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : minimum L / 2 ≤ coveringRadius L := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have hL : L = ⊥ := Subsingleton.elim L ⊥
    rw [hL, minimum_bot, coveringRadius_eq_zero_of_subsingleton, zero_div]
  · have : ProperSpace E := FiniteDimensional.proper ℝ E
    obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ZLattice.ne_bot L)
    let u : E := (1 / 2 : ℝ) • v
    have hinf : minimum L / 2 ≤ Metric.infDist u (L : Set E) := by
      refine (Metric.le_infDist ⟨0, L.zero_mem⟩).mpr fun w hw ↦ ?_
      by_cases hvw : v - (2 : ℤ) • w = 0
      · have hw0 : w ≠ 0 := fun h0 ↦ hv0 (by simpa [h0] using sub_eq_zero.mp hvw)
        have h2w : v = (2 : ℝ) • w := by
          simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat] using sub_eq_zero.mp hvw
        have hle := minimum_le_norm hw hw0
        have hnorm_v : ‖v‖ = 2 * ‖w‖ := by
          rw [h2w, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
        linarith [minimum_pos (ZLattice.ne_bot L)]
      · have hle := minimum_le_norm (L.sub_mem hvL (L.smul_mem 2 hw)) hvw
        have h2 : v - (2 : ℤ) • w = (2 : ℝ) • (u - w) := by
          simp only [u, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_ofNat, smul_sub, smul_smul]
          norm_num
        rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, ← dist_eq_norm] at hle
        linarith
    exact hinf.trans (infDist_le_coveringRadius L u)

/-- The covering radius of a full-rank discrete lattice in positive dimension is strictly
positive. -/
theorem coveringRadius_pos [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : 0 < coveringRadius L := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact (half_pos (minimum_pos (ZLattice.ne_bot L))).trans_le
    (half_mul_minimum_le_coveringRadius L)

/-- Covering radius upper bound via the last successive minimum ([Banaszczyk1993], p. 626):
`μ(L) ≤ (n / 2) * λ_n(L)`. -/
theorem coveringRadius_le_half_finrank_mul_successiveMinimum (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    coveringRadius L ≤ (finrank ℝ E : ℝ) / 2 * successiveMinimum L (finrank ℝ E) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [coveringRadius_eq_zero_of_subsingleton, finrank_zero_of_subsingleton, Nat.cast_zero,
      zero_div, zero_mul]
  · have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, Module.finrank_pos⟩⟩
    obtain ⟨v, hv_li, hvL, hv_norm⟩ :=
      exists_linearIndependent_norm_le_successiveMinimum L (le_refl (finrank ℝ E))
    let b := basisOfLinearIndependentOfCardEqFinrank hv_li (Fintype.card_fin _)
    refine coveringRadius_le_of_forall_infDist_le L fun u ↦ ?_
    let k : Fin (finrank ℝ E) → ℤ := fun i ↦ round (b.repr u i)
    let w : E := ∑ i, k i • v i
    have hwL : w ∈ L := L.sum_mem fun i _ ↦ L.smul_mem (k i) (hvL i)
    refine (Metric.infDist_le_dist_of_mem hwL).trans ?_
    have hdiff : u - w = ∑ i, (b.repr u i - (k i : ℝ)) • v i := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [w, b, coe_basisOfLinearIndependentOfCardEqFinrank, ← Int.cast_smul_eq_zsmul ℝ,
        ← Finset.sum_sub_distrib, ← sub_smul]
    rw [dist_eq_norm, hdiff]
    calc
      ‖∑ i, (b.repr u i - (k i : ℝ)) • v i‖
        ≤ ∑ i, ‖(b.repr u i - (k i : ℝ)) • v i‖ := norm_sum_le _ _
      _ = ∑ i, |b.repr u i - (k i : ℝ)| * ‖v i‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _i : Fin (finrank ℝ E), (1 / 2 : ℝ) * successiveMinimum L (finrank ℝ E) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (abs_sub_round _) (hv_norm i) (norm_nonneg _) (by norm_num)
      _ = (finrank ℝ E : ℝ) / 2 * successiveMinimum L (finrank ℝ E) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- In dimension `1`, the covering radius equals half the first minimum: `μ(L) = λ₁(L) / 2`. -/
theorem coveringRadius_eq_half_mul_minimum_of_finrank_eq_one (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : finrank ℝ E = 1) :
    coveringRadius L = minimum L / 2 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hupp := coveringRadius_le_half_finrank_mul_successiveMinimum L
  rw [hn, Nat.cast_one, successiveMinimum_one L (ZLattice.ne_bot L)] at hupp
  linarith [half_mul_minimum_le_coveringRadius L]

end MinimaComparison

section DimensionTwo

private theorem twoD_voronoi {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : -(1 / 2) ≤ b) (hb1 : b ≤ 1 / 2) :
    ∃ j₁ j₂ : ℤ, (1 - t ^ 2) * (a - j₁) ^ 2 + (b - j₂ - j₁ * t) ^ 2 ≤ (1 - t ^ 2) / 2 := by
  have hpoly (u : ℝ) : 0 ≤ (1 - t) * ((1 + t) * u - 1 / 2) ^ 2 + t * (1 - t - t ^ 2) / 2 :=
    add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (div_nonneg (mul_nonneg ht0 (by nlinarith only [ht0, ht1])) zero_le_two)
  have hpos : 0 < 1 + t := by linarith
  have hsplit {a' v₀ v₁ : ℝ} (ha0' : 0 ≤ a') (ha1' : a' ≤ 1)
      (hwt : (1 - a') * v₀ + a' * v₁ ≤ (1 - t ^ 2) / 2) :
      v₀ ≤ (1 - t ^ 2) / 2 ∨ v₁ ≤ (1 - t ^ 2) / 2 := by
    rcases le_total v₀ v₁ with hle | hle
    · exact Or.inl (by linarith [mul_nonneg ha0' (sub_nonneg.mpr hle)])
    · exact Or.inr (by linarith [mul_nonneg (sub_nonneg.mpr ha1') (sub_nonneg.mpr hle)])
  by_cases hbc : t - 1 / 2 ≤ b
  · wlog hx : 0 ≤ b - a * t generalizing a b
    · obtain ⟨j₁, j₂, hj⟩ := this (a := 1 - a) (b := t - b) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      refine ⟨1 - j₁, -j₂, ?_⟩
      convert hj using 1
      push_cast
      ring
    have hid : (1 + t) * ((1 - t ^ 2) / 2 - a * (1 - a) - (1 / 2 - a * t) ^ 2) =
        (1 - t) * ((1 + t) * a - 1 / 2) ^ 2 + t * (1 - t - t ^ 2) / 2 := by ring
    rcases hsplit (v₀ := (1 - t ^ 2) * a ^ 2 + b ^ 2)
        (v₁ := (1 - t ^ 2) * (a - 1) ^ 2 + (b - t) ^ 2) ha0 ha1 (by
      linarith [nonneg_of_mul_nonneg_right (hid ▸ hpoly a) hpos,
        pow_le_pow_left₀ hx (by linarith : b - a * t ≤ 1 / 2 - a * t) 2,
        show (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) +
          a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b - t) ^ 2) = a * (1 - a) + (b - a * t) ^ 2 by ring])
      with h0 | h1
    · exact ⟨0, 0, by simpa only [Int.cast_zero, sub_zero, zero_mul] using h0⟩
    · exact ⟨1, 0, by simpa only [Int.cast_one, Int.cast_zero, sub_zero, one_mul] using h1⟩
  · have hbc' : b ≤ t - 1 / 2 := le_of_not_ge hbc
    clear hbc
    wlog hx : 0 ≤ b + a * (1 - t) generalizing a b
    · obtain ⟨j₁, j₂, hj⟩ := this (a := 1 - a) (b := t - 1 - b) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      refine ⟨1 - j₁, -1 - j₂, ?_⟩
      convert hj using 1
      push_cast
      ring
    have hid : (1 + t) * ((1 - t ^ 2) / 2 - 2 * (1 - t) * a * (1 - a) -
        (1 / 2 - (1 - a) * (1 - t)) ^ 2) =
        (1 - t) * ((1 + t) * (1 - a) - 1 / 2) ^ 2 + t * (1 - t - t ^ 2) / 2 := by ring
    rcases hsplit (v₀ := (1 - t ^ 2) * a ^ 2 + b ^ 2)
        (v₁ := (1 - t ^ 2) * (a - 1) ^ 2 + (b + 1 - t) ^ 2) ha0 ha1 (by
      linarith [nonneg_of_mul_nonneg_right (hid ▸ hpoly (1 - a)) hpos,
        pow_le_pow_left₀ hx (by linarith : b + a * (1 - t) ≤ 1 / 2 - (1 - a) * (1 - t)) 2,
        show (1 - a) * ((1 - t ^ 2) * a ^ 2 + b ^ 2) +
          a * ((1 - t ^ 2) * (a - 1) ^ 2 + (b + 1 - t) ^ 2) =
          2 * (1 - t) * a * (1 - a) + (b + a * (1 - t)) ^ 2 by ring]) with h0 | h1
    · exact ⟨0, 0, by simpa only [Int.cast_zero, sub_zero, zero_mul] using h0⟩
    · exact ⟨1, -1, by simpa only [Int.cast_one, Int.cast_neg, sub_neg_eq_add, one_mul] using h1⟩

private theorem coveringRadius_le_div_sqrt_two_of_nonneg
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (hn : finrank ℝ E = 2)
    {w₁ w₂ w_perp : E} (hw₁ : w₁ ∈ L) (hw₂ : w₂ ∈ L) (hw₂0 : w₂ ≠ 0)
    (horth : ⟪w_perp, w₂⟫ = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hdecomp : w₁ = t • w₂ + w_perp) (hnorm : ‖w₂‖ ≤ ‖w₁‖) :
    coveringRadius L ≤ ‖w_perp‖ / Real.sqrt 2 := by
  have hw_perp0 : w_perp ≠ 0 := fun h0 ↦ by
    rw [hdecomp, h0, add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at hnorm
    nlinarith [norm_pos_iff.mpr hw₂0]
  have h1t : 0 < 1 - t ^ 2 := by nlinarith
  have hsq_orth (c d : ℝ) :
      ‖c • w_perp + d • w₂‖ ^ 2 = c ^ 2 * ‖w_perp‖ ^ 2 + d ^ 2 * ‖w₂‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth, mul_zero,
      mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs]
  have hperp_ge : (1 - t ^ 2) * ‖w₂‖ ^ 2 ≤ ‖w_perp‖ ^ 2 := by
    have hsq1 := hsq_orth 1 t
    rw [one_smul, one_pow, one_mul, add_comm, ← hdecomp] at hsq1
    nlinarith [pow_le_pow_left₀ (norm_nonneg w₂) hnorm 2]
  let v : Fin 2 → E := ![‖w_perp‖⁻¹ • w_perp, ‖w₂‖⁻¹ • w₂]
  have hon : Orthonormal ℝ v :=
    ⟨fun i ↦ by fin_cases i <;> [exact norm_smul_inv_norm hw_perp0; exact norm_smul_inv_norm hw₂0],
     fun i j hij ↦ by
       fin_cases i <;> fin_cases j
       · exact absurd rfl hij
       · simp [v, real_inner_smul_left, real_inner_smul_right, horth]
       · simp [v, real_inner_smul_left, real_inner_smul_right, real_inner_comm w₂ w_perp ▸ horth]
       · exact absurd rfl hij⟩
  let e := OrthonormalBasis.mk hon <| (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hon.linearIndependent).trans (by simp [hn]))).ge
  refine coveringRadius_le_of_forall_infDist_le L fun u ↦ ?_
  have hu_eq : u = ⟪u, ‖w_perp‖⁻¹ • w_perp⟫ • (‖w_perp‖⁻¹ • w_perp) +
      ⟪u, ‖w₂‖⁻¹ • w₂⟫ • (‖w₂‖⁻¹ • w₂) := by
    simpa only [Fin.sum_univ_two, real_inner_comm u, e, OrthonormalBasis.coe_mk, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] using
      (e.sum_repr' u).symm
  let x₁ : ℝ := ⟪u, ‖w_perp‖⁻¹ • w_perp⟫ / ‖w_perp‖
  let x₂ : ℝ := ⟪u, ‖w₂‖⁻¹ • w₂⟫ / ‖w₂‖
  let k₁ : ℤ := ⌊x₁⌋
  let k₂ : ℤ := round (x₂ - k₁ * t)
  have hb := abs_le.mp (abs_sub_round (x₂ - k₁ * t))
  obtain ⟨j₁, j₂, hj⟩ := twoD_voronoi ht0 ht1 (sub_nonneg.mpr (Int.floor_le x₁))
    (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x₁)).le hb.1 hb.2
  refine (Metric.infDist_le_dist_of_mem
    (L.add_mem (L.smul_mem (k₁ + j₁) hw₁) (L.smul_mem (k₂ + j₂) hw₂))).trans ?_
  have hdiff : u - ((k₁ + j₁) • w₁ + (k₂ + j₂) • w₂) =
      (x₁ - k₁ - j₁) • w_perp + ((x₂ - k₁ * t - k₂) - j₂ - j₁ * t) • w₂ := by
    rw [hu_eq, hdecomp]
    simp only [x₁, x₂, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_add, smul_add, smul_smul,
      div_eq_mul_inv]
    module
  have hsq_le : ‖u - ((k₁ + j₁) • w₁ + (k₂ + j₂) • w₂)‖ ^ 2 ≤ (‖w_perp‖ / Real.sqrt 2) ^ 2 := by
    rw [hdiff, hsq_orth, div_pow, Real.sq_sqrt zero_le_two]
    exact le_of_mul_le_mul_left (by nlinarith [sq_nonneg ((x₂ - k₁ * t - k₂) - j₂ - j₁ * t)]) h1t
  exact dist_eq_norm u _ ▸ le_of_sq_le_sq hsq_le (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))

/-- In dimension `2`, any reduced lattice pair `w₁, w₂ ∈ L` with `w₁ = t • w₂ + w_perp`,
`w_perp ⊥ w₂`, `|t| ≤ 1 / 2`, and `‖w₂‖ ≤ ‖w₁‖` bounds the covering radius by `‖w_perp‖ / √2`. -/
theorem coveringRadius_le_div_sqrt_two_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) (hn : finrank ℝ E = 2)
    {w₁ w₂ w_perp : E} (hw₁ : w₁ ∈ L) (hw₂ : w₂ ∈ L) (hw₂0 : w₂ ≠ 0)
    (horth : ⟪w_perp, w₂⟫ = 0) {t : ℝ} (ht : |t| ≤ 1 / 2)
    (hdecomp : w₁ = t • w₂ + w_perp) (hnorm : ‖w₂‖ ≤ ‖w₁‖) :
    coveringRadius L ≤ ‖w_perp‖ / Real.sqrt 2 := by
  rcases abs_le.mp ht with ⟨htlo, hthi⟩
  rcases le_total 0 t with ht0 | ht0
  · exact coveringRadius_le_div_sqrt_two_of_nonneg L hn hw₁ hw₂ hw₂0 horth ht0 hthi
      hdecomp hnorm
  · exact coveringRadius_le_div_sqrt_two_of_nonneg L hn hw₁ (L.neg_mem hw₂) (neg_ne_zero.mpr hw₂0)
      (by simpa only [inner_neg_right, neg_eq_zero] using horth) (t := -t)
      (by linarith) (by linarith) (by simpa only [neg_smul, smul_neg, neg_neg] using hdecomp)
      (by simpa only [norm_neg] using hnorm)

end DimensionTwo

end Cslib.ForMathlib.ZLattice
