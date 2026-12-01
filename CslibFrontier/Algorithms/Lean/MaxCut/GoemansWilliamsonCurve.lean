/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Goemans–Williamson Tradeoff Curve for MAX-CUT

This module formalizes the large-cut approximation curve of Goemans and Williamson
[GoemansWilliamson1995, Section 3.1, Theorem 3.1.1] for random-hyperplane rounding of supplied
unit-vector solutions to the MAX-CUT semidefinite relaxation.

## Source mapping

In [GoemansWilliamson1995, Section 3.1], for nonnegative edge weights with positive total weight
`W_tot = ∑ e, w e`, the paper defines `h(x) = arccos (1 - 2 * x) / π`, lets `γ ≈ 0.84458` be the
minimizer of `h(x) / x` on `(0, 1]`, and sets `A = sdpValue ends w v / W_tot` (here
`sdpFraction ends w v`). In `CslibFrontier.Foundations.Analysis.SpecialFunctions.GoemansWilliamson`,
`Real.thetaGW ∈ (π / 2, 3π / 4)` is the unique solution in `(0, π)` of `tan (θ / 2) = θ`, where the
tangent in `Real.goemansWilliamson_tangent_ineq` passes through the origin with slope
`Real.goemansWilliamsonConstant`; this yields `γ = (1 - cos Real.thetaGW) / 2` as the minimizer of
`h(x) / x` on `(0, 1]` with minimum value `h(γ) / γ = Real.goemansWilliamsonConstant`
(`Real.isMinOn_arccos_one_sub_two_mul_div`,
`Real.arccos_one_sub_two_mul_div_eq_goemansWilliamsonConstant`).

* `goemansWilliamson_large_cut_guarantee` is [GoemansWilliamson1995, Theorem 3.1.1]: whenever
  supplied unit vectors `v` satisfy `A ≥ γ`, random-hyperplane rounding achieves expected cut
  weight at least `(h(A) / A) * sdpValue ends w v`.
* `goemansWilliamson_curve_guarantee` is the angle-parameterized form: for `θ ∈ [Real.thetaGW, π]`
  and supplied unit vectors `v` with `(1 - cos θ) / 2 ≤ sdpFraction ends w v`, random-hyperplane
  rounding achieves expected cut fraction at least `θ / π`.
* `goemansWilliamson_curve_of_maxCutOpt`, `goemansWilliamson_three_fourths`,
  `goemansWilliamson_four_fifths`, and `goemansWilliamson_near_bipartite` specialize the curve to
  supplied unit vectors `v` assumed to be exact maximizers of `sdpValue ends w` under lower bounds
  on `maxCutOpt ends w`, with the `ε → 0⁺` asymptotic expansion in
  `goemansWilliamson_near_bipartite_isLittleO`.

## Scope and limitations

As in `CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson`, every bound here analyzes exact
standard-Gaussian (`stdGaussian F`) random-hyperplane rounding of supplied unit vectors `v`.
In `goemansWilliamson_curve_of_maxCutOpt` and its corollaries, exact SDP optimality
`IsMaxOn (sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v` is taken as a hypothesis; solving the
semidefinite program `(SD)` in polynomial time yields only additive `ε`-optimality
(`h(A) / A - ε` in [GoemansWilliamson1995, Section 3.1 and Section 4.1]) and is not formalized
here.

## Main definitions

* `Cslib.Algorithms.Lean.MaxCut.cutFraction`
* `Cslib.Algorithms.Lean.MaxCut.maxCutOpt`
* `Cslib.Algorithms.Lean.MaxCut.sdpFraction`

## Main results

* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_curve_guarantee`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_large_cut_guarantee`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_curve_of_maxCutOpt`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_three_fourths`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_four_fifths`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_near_bipartite`
* `Cslib.Algorithms.Lean.MaxCut.goemansWilliamson_near_bipartite_isLittleO`

## References

* [GoemansWilliamson1995]
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Cslib.Algorithms.Lean.MaxCut

section Definitions

/-- Normalized cut fraction of a weighted multigraph `(ends, w)` under a bipartition `side`. -/
@[expose] noncomputable def cutFraction {ι V : Type*} [Fintype ι] (ends : ι → V × V) (w : ι → ℝ)
    (side : V → Bool) : ℝ :=
  cutValue ends w side / ∑ e, w e

/-- Optimal Max-Cut fraction `Opt(G)` of a weighted multigraph. -/
@[expose] noncomputable def maxCutOpt {ι V : Type*} [Fintype ι] (ends : ι → V × V) (w : ι → ℝ) :
    ℝ :=
  sSup (Set.range (cutFraction ends w))

/-- Normalized Goemans–Williamson SDP objective `A` [GoemansWilliamson1995, Section 3.1] for a
vector assignment `v : V → F`. -/
@[expose] noncomputable def sdpFraction {ι V F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (ends : ι → V × V) (w : ι → ℝ) (v : V → F) : ℝ :=
  sdpValue ends w v / ∑ e, w e

/-- Any bipartition cuts at most fraction `1` of the total weight when weights are nonnegative. -/
theorem cutFraction_le_one {ι V : Type*} [Fintype ι] (ends : ι → V × V) {w : ι → ℝ}
    (hw : ∀ e, 0 ≤ w e) (side : V → Bool) :
    cutFraction ends w side ≤ 1 := by
  rw [cutFraction]
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun e _ => hw e) with h0 | hpos
  · rw [← h0, div_zero]
    exact zero_le_one
  · rw [div_le_one hpos, cutValue]
    exact Finset.sum_le_sum fun e _ => by split_ifs <;> [exact le_rfl; exact hw e]

/-- For any finite weighted multigraph with nonnegative weights, `cutFraction` is bounded above by
`maxCutOpt`. -/
theorem cutFraction_le_maxCutOpt {ι V : Type*} [Fintype ι] (ends : ι → V × V) {w : ι → ℝ}
    (hw : ∀ e, 0 ≤ w e) (side : V → Bool) :
    cutFraction ends w side ≤ maxCutOpt ends w := by
  refine le_csSup ⟨1, ?_⟩ ⟨side, rfl⟩
  rintro _ ⟨s, rfl⟩
  exact cutFraction_le_one ends hw s

/-- A proper 2-coloring cuts fraction `1` of the edges. -/
theorem cutFraction_eq_one_of_forall_ne {ι V : Type*} [Fintype ι] (ends : ι → V × V) {w : ι → ℝ}
    (hsum : 0 < ∑ e, w e) {side : V → Bool} (hside : ∀ e, side (ends e).1 ≠ side (ends e).2) :
    cutFraction ends w side = 1 := by
  rw [cutFraction, cutValue]
  have hcut : (∑ e : ι, if side (ends e).1 ≠ side (ends e).2 then w e else 0) =
      ∑ e : ι, w e := Finset.sum_congr rfl fun e _ => by simp [hside e]
  rw [hcut, div_self hsum.ne']

end Definitions

section GoemansWilliamsonCurve

private theorem inner_unit_mem_Icc {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1) (i j : V) :
    -1 ≤ ⟪v i, v j⟫ ∧ ⟪v i, v j⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm (v i) (v j)
  rw [hv, hv, mul_one] at h
  exact abs_le.1 h

private theorem sdpFraction_le_one {ι V F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hsum : 0 < ∑ e : ι, w e) {v : V → F} (hv : ∀ i, ‖v i‖ = 1) :
    sdpFraction ends w v ≤ 1 := by
  rw [sdpFraction, div_le_one hsum, sdpValue]
  refine Finset.sum_le_sum fun e _ => ?_
  have h1 := (inner_unit_mem_Icc hv (ends e).1 (ends e).2).1
  nlinarith [hw e]

private theorem thetaGW_le_of_cos_le {θ : ℝ} (h0 : 0 ≤ θ)
    (hcos : Real.cos θ ≤ Real.cos thetaGW) : thetaGW ≤ θ := by
  by_contra hlt
  push Not at hlt
  have hgw_le : thetaGW ≤ Real.pi := by linarith [thetaGW_mem_Ioo_pi_div_two.2, Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi h0 hgw_le hlt
  linarith

/-- **Goemans–Williamson approximation curve (angle-parameterized form of Theorem 3.1.1)**: for
every `θ ∈ [Real.thetaGW, π]` and any supplied unit vectors `v : V → F` satisfying
`1 / 2 - 1 / 2 * cos θ ≤ sdpFraction ends w v`, exact Gaussian random-hyperplane rounding cuts at
least an expected `θ / π` fraction of the edges [GoemansWilliamson1995, Section 3.1,
Theorem 3.1.1].

Under the §3.1 notation `h(x) = arccos (1 - 2 * x) / π` and cutoff
`γ = (1 - cos Real.thetaGW) / 2`, the angle range `θ ∈ [Real.thetaGW, π]` corresponds to
SDP fraction thresholds `(1 - cos θ) / 2 ∈ [γ, 1]`. -/
theorem goemansWilliamson_curve_guarantee {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    {θ : ℝ} (hθ_lo : thetaGW ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hsdp : 1 / 2 - 1 / 2 * Real.cos θ ≤ sdpFraction ends w v) :
    θ / Real.pi ≤
      ∫ r, cutFraction ends w (hyperplaneSide v r) ∂stdGaussian F := by
  have hint : ∫ r, cutFraction ends w (hyperplaneSide v r) ∂stdGaussian F =
      (∑ e : ι, w e * (Real.arccos ⟪v (ends e).1, v (ends e).2⟫ / Real.pi)) / ∑ e : ι, w e := by
    simp only [cutFraction, integral_div, integral_cutValue_hyperplaneSide ends w hv]
  rw [hint]
  rcases hθ_hi.eq_or_lt with rfl | hθ_lt
  · -- Endpoint `θ = π`: `sdpFraction ≥ 1` forces `⟪v_i, v_j⟫ = -1` on every positive-weight edge.
    rw [Real.cos_pi] at hsdp
    have hsdp1 : ∑ e : ι, w e ≤ sdpValue ends w v := by
      rw [sdpFraction, le_div_iff₀ hsum] at hsdp
      linarith
    have hedge_eq : ∀ e : ι, w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 = w e := by
      have hle : ∀ e ∈ (Finset.univ : Finset ι),
          w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 ≤ w e := fun e _ => by
        have h1 := (inner_unit_mem_Icc hv (ends e).1 (ends e).2).1
        nlinarith [hw e]
      have hsum_eq : ∑ e : ι, (w e - w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hle' : ∑ e : ι, w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 ≤ ∑ e : ι, w e :=
          Finset.sum_le_sum hle
        change ∑ e : ι, w e ≤ ∑ e : ι, w e * (1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 at hsdp1
        linarith
      intro e
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e' he' => sub_nonneg.2 (hle e' he')).1
        hsum_eq e (Finset.mem_univ e)
      linarith
    have hcut_eq : ∑ e : ι, w e * (Real.arccos ⟪v (ends e).1, v (ends e).2⟫ / Real.pi) =
        ∑ e : ι, w e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases (hw e).eq_or_lt with h0 | hwpos
      · simp [← h0]
      · have hinner : ⟪v (ends e).1, v (ends e).2⟫ = -1 := by
          have := hedge_eq e
          nlinarith
        rw [hinner, Real.arccos_neg_one, div_self Real.pi_ne_zero, mul_one]
    rw [hcut_eq, div_self hsum.ne', div_self Real.pi_ne_zero]
  · -- Interior `θ ∈ [thetaGW, π)`: apply the global tangent inequality edge-by-edge.
    have hθ_gt : Real.pi / 2 < θ := lt_of_lt_of_le thetaGW_mem_Ioo_pi_div_two.1 hθ_lo
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ_lt
    have hpt : ∀ e : ι,
        w e * (θ / Real.pi + 2 / (Real.pi * Real.sin θ) *
          ((1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 - (1 - Real.cos θ) / 2)) ≤
          w e * (Real.arccos ⟪v (ends e).1, v (ends e).2⟫ / Real.pi) := by
      intro e
      have hinner := inner_unit_mem_Icc hv (ends e).1 (ends e).2
      have ht := goemansWilliamson_tangent_ineq (t := Real.arccos ⟪v (ends e).1, v (ends e).2⟫)
        hθ_lo hθ_lt (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      rw [Real.cos_arccos hinner.1 hinner.2] at ht
      exact mul_le_mul_of_nonneg_left ht (hw e)
    have hsum_le := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hpt e
    have hlhs : (∑ e : ι, w e * (θ / Real.pi + 2 / (Real.pi * Real.sin θ) *
        ((1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 - (1 - Real.cos θ) / 2))) / ∑ e : ι, w e =
        θ / Real.pi + 2 / (Real.pi * Real.sin θ) *
          (sdpFraction ends w v - (1 / 2 - 1 / 2 * Real.cos θ)) := by
      have hexp : ∑ e : ι, w e * (θ / Real.pi + 2 / (Real.pi * Real.sin θ) *
          ((1 - ⟪v (ends e).1, v (ends e).2⟫) / 2 - (1 - Real.cos θ) / 2)) =
          (∑ e : ι, w e) * (θ / Real.pi) +
            2 / (Real.pi * Real.sin θ) *
              (sdpValue ends w v - (∑ e : ι, w e) * (1 / 2 - 1 / 2 * Real.cos θ)) := by
        simp only [sdpValue, Finset.sum_mul, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => by ring
      rw [hexp, sdpFraction]
      field_simp [hsum.ne', Real.pi_ne_zero, hsin_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hsum_le hsum.le
    rw [hlhs] at hdiv
    have hnonneg : 0 ≤ 2 / (Real.pi * Real.sin θ) *
        (sdpFraction ends w v - (1 / 2 - 1 / 2 * Real.cos θ)) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hsdp)
    linarith

/-- **Goemans–Williamson, Theorem 3.1.1.** For nonnegative edge weights with positive total weight
and supplied unit vectors `v : V → F` whose normalized SDP value `A = sdpFraction ends w v`
satisfies `A ≥ γ = (1 - cos Real.thetaGW) / 2`, exact Gaussian random-hyperplane rounding achieves
expected cut weight at least `(h(A) / A) * sdpValue ends w v`, where
`h(x) = arccos (1 - 2 * x) / π` [GoemansWilliamson1995, Section 3.1, Theorem 3.1.1].

By `Real.isMinOn_arccos_one_sub_two_mul_div` and
`Real.arccos_one_sub_two_mul_div_eq_goemansWilliamsonConstant`, `γ` minimizes `h(x) / x` on
`(0, 1]` with minimum value `Real.goemansWilliamsonConstant`, so `h(A) / A ≥ α` on `[γ, 1]`. -/
theorem goemansWilliamson_large_cut_guarantee {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hsdp : (1 - Real.cos thetaGW) / 2 ≤ sdpFraction ends w v) :
    (Real.arccos (1 - 2 * sdpFraction ends w v) / Real.pi / sdpFraction ends w v) *
        sdpValue ends w v ≤
      ∫ r, cutValue ends w (hyperplaneSide v r) ∂stdGaussian F := by
  set A : ℝ := sdpFraction ends w v
  have hA_pos : 0 < A := lt_of_lt_of_le (by linarith [one_sub_cos_thetaGW_div_two_mem_Ioo.1]) hsdp
  have hA_le : A ≤ 1 := sdpFraction_le_one ends hw hsum hv
  set θ : ℝ := Real.arccos (1 - 2 * A)
  have hcos_θ : Real.cos θ = 1 - 2 * A :=
    Real.cos_arccos (by linarith) (by linarith)
  have hθ_lo : thetaGW ≤ θ :=
    thetaGW_le_of_cos_le (Real.arccos_nonneg _) (by linarith)
  have hcurve := goemansWilliamson_curve_guarantee ends hw hsum hv hθ_lo (Real.arccos_le_pi _)
    (by linarith)
  simp only [cutFraction, integral_div] at hcurve
  rw [le_div_iff₀ hsum] at hcurve
  have hlhs : (θ / Real.pi / A) * sdpValue ends w v = θ / Real.pi * ∑ e : ι, w e := by
    have hval : A * ∑ e : ι, w e = sdpValue ends w v := div_mul_cancel₀ _ hsum.ne'
    rw [← hval]
    field_simp [hA_pos.ne']
  exact hlhs.trans_le hcurve

/-- **Tradeoff curve from `maxCutOpt` for exact SDP-optimal vectors**: for supplied unit vectors
`v : V → F` satisfying the exact SDP optimality hypothesis `hopt` and `θ ∈ [Real.thetaGW, π]` with
`1 / 2 - 1 / 2 * cos θ ≤ maxCutOpt ends w`, exact Gaussian random-hyperplane rounding achieves
expected cut fraction at least `θ / π` [GoemansWilliamson1995, Section 3.1, Theorem 3.1.1].

Exact SDP optimality of `v` is a hypothesis here; solving the SDP relaxation in polynomial time
yields only additive `ε`-optimality [GoemansWilliamson1995, Section 4.1]. -/
theorem goemansWilliamson_curve_of_maxCutOpt {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hopt : IsMaxOn (sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v)
    {θ : ℝ} (hθ_lo : thetaGW ≤ θ) (hθ_hi : θ ≤ Real.pi)
    (hcut : 1 / 2 - 1 / 2 * Real.cos θ ≤ maxCutOpt ends w) :
    θ / Real.pi ≤
      ∫ r, cutFraction ends w (hyperplaneSide v r) ∂stdGaussian F := by
  have hsdp_ge : maxCutOpt ends w ≤ sdpFraction ends w v := by
    refine csSup_le ⟨cutFraction ends w fun _ => false, ⟨_, rfl⟩⟩ ?_
    rintro _ ⟨side, rfl⟩
    rw [cutFraction, sdpFraction]
    refine div_le_div_of_nonneg_right ?_ hsum.le
    have := cutValue_le_sdpValue_add (ε := 0) hv
      (fun v' hv' => by simpa using isMaxOn_iff.1 hopt v' hv') side
    linarith
  exact goemansWilliamson_curve_guarantee ends hw hsum hv hθ_lo hθ_hi (hcut.trans hsdp_ge)

/-- **Explicit `3 / 4` regime (at `θ = 3π / 4`)**: for supplied unit vectors `v : V → F` satisfying
the exact SDP optimality hypothesis `hopt` on an instance with
`1 / 2 + 1 / (2 * √2) ≤ maxCutOpt ends w`, exact Gaussian random-hyperplane rounding achieves
expected cut fraction at least `3 / 4`. Exact SDP optimality is a hypothesis here
[GoemansWilliamson1995, Section 3.1 and Section 4.1]. -/
theorem goemansWilliamson_three_fourths {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hopt : IsMaxOn (sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v)
    (hcut : 1 / 2 + 1 / (2 * √2) ≤ maxCutOpt ends w) :
    (3 / 4 : ℝ) ≤
      ∫ r, cutFraction ends w (hyperplaneSide v r) ∂stdGaussian F := by
  have hcos : 1 / 2 - 1 / 2 * Real.cos (3 * Real.pi / 4) = 1 / 2 + 1 / (2 * √2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsqrt2]
    nlinarith
  have hθ := goemansWilliamson_curve_of_maxCutOpt ends hw hsum hv hopt
    thetaGW_mem_Ioo_pi_div_two.2.le (by linarith [Real.pi_pos]) (hcos ▸ hcut)
  rwa [show 3 * Real.pi / 4 / Real.pi = 3 / 4 by field_simp [Real.pi_ne_zero]] at hθ

/-- **Explicit `4 / 5` regime (at `θ = 4π / 5`)**: for supplied unit vectors `v : V → F` satisfying
the exact SDP optimality hypothesis `hopt` on an instance with
`5 / 8 + √5 / 8 ≤ maxCutOpt ends w`, exact Gaussian random-hyperplane rounding achieves expected
cut fraction at least `4 / 5`. Exact SDP optimality is a hypothesis here
[GoemansWilliamson1995, Section 3.1 and Section 4.1]. -/
theorem goemansWilliamson_four_fifths {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hopt : IsMaxOn (sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v)
    (hcut : 5 / 8 + √5 / 8 ≤ maxCutOpt ends w) :
    (4 / 5 : ℝ) ≤
      ∫ r, cutFraction ends w (hyperplaneSide v r) ∂stdGaussian F := by
  have hcos : 1 / 2 - 1 / 2 * Real.cos (4 * Real.pi / 5) = 5 / 8 + √5 / 8 := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub, Real.cos_pi_div_five]
    ring
  have hlo : thetaGW ≤ 4 * Real.pi / 5 :=
    thetaGW_mem_Ioo_pi_div_two.2.le.trans (by linarith [Real.pi_pos])
  have hθ := goemansWilliamson_curve_of_maxCutOpt ends hw hsum hv hopt
    hlo (by linarith [Real.pi_pos]) (hcos ▸ hcut)
  rwa [show 4 * Real.pi / 5 / Real.pi = 4 / 5 by field_simp [Real.pi_ne_zero]] at hθ

/-- **Near-bipartite regime (`Opt(G) ≥ 1 - ε`)**: for `0 ≤ ε ≤ 1 - γ = (1 + cos Real.thetaGW) / 2`
and supplied unit vectors `v : V → F` satisfying the exact SDP optimality hypothesis `hopt` on an
instance with `1 - ε ≤ maxCutOpt ends w`, exact Gaussian random-hyperplane rounding achieves
expected cut fraction at least `1 - (2 / π) * arcsin √ε`. Exact SDP optimality is a hypothesis here
[GoemansWilliamson1995, Section 3.1 and Section 4.1]. -/
theorem goemansWilliamson_near_bipartite {ι V F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ends : ι → V × V) {w : ι → ℝ} (hw : ∀ e, 0 ≤ w e) (hsum : 0 < ∑ e : ι, w e)
    {v : V → F} (hv : ∀ i, ‖v i‖ = 1)
    (hopt : IsMaxOn (sdpValue ends w) {v' | ∀ i, ‖v' i‖ = 1} v)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_hi : ε ≤ (1 + Real.cos thetaGW) / 2)
    (hcut : 1 - ε ≤ maxCutOpt ends w) :
    1 - 2 / Real.pi * Real.arcsin √ε ≤
      ∫ r, cutFraction ends w (hyperplaneSide v r) ∂stdGaussian F := by
  have hε1 : ε ≤ 1 := by linarith [Real.cos_le_one thetaGW]
  set θ : ℝ := Real.pi - 2 * Real.arcsin √ε
  have hsqrt_le : √ε ≤ 1 := Real.sqrt_le_one.2 hε1
  have harc_nn : 0 ≤ Real.arcsin √ε := Real.arcsin_nonneg.2 (Real.sqrt_nonneg ε)
  have harc_le : Real.arcsin √ε ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hθ_hi : θ ≤ Real.pi := by simp only [θ]; linarith
  have hcos_θ : 1 / 2 - 1 / 2 * Real.cos θ = 1 - ε := by
    simp only [θ]
    rw [Real.cos_pi_sub, Real.cos_two_mul',
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε]) hsqrt_le, Real.sq_sqrt hε0]
    have hsq := Real.sin_sq_add_cos_sq (Real.arcsin √ε)
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ε]) hsqrt_le, Real.sq_sqrt hε0] at hsq
    linarith
  have hθ_lo : thetaGW ≤ θ :=
    thetaGW_le_of_cos_le (by simp only [θ]; linarith) (by linarith)
  have hmain := goemansWilliamson_curve_of_maxCutOpt ends hw hsum hv hopt hθ_lo hθ_hi
    (hcos_θ.symm ▸ hcut)
  refine le_trans ?_ hmain
  have heq : θ / Real.pi = 1 - 2 / Real.pi * Real.arcsin √ε := by
    simp only [θ]
    field_simp [Real.pi_ne_zero]
  exact heq.ge

/-- **Little-o asymptotic expansion**: as `ε → 0⁺`,
`1 - (2 / π) * arcsin √ε = 1 - (2 / π) * √ε - o(√ε)`. -/
theorem goemansWilliamson_near_bipartite_isLittleO :
    (fun ε : ℝ => (1 - 2 / Real.pi * Real.arcsin √ε) - (1 - 2 / Real.pi * √ε)) =o[𝓝[>] 0]
      (fun ε : ℝ => √ε) := by
  have hd : HasDerivAt Real.arcsin 1 0 := by
    simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
  have hlo : (fun u : ℝ => Real.arcsin u - u) =o[𝓝 0] (fun u : ℝ => u) := by
    simpa only [Real.arcsin_zero, sub_zero, smul_eq_mul, mul_one] using hd.isLittleO
  have htend : Tendsto (fun ε : ℝ => √ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomp := (hlo.comp_tendsto htend).const_mul_left (-(2 / Real.pi))
  refine hcomp.congr' (Eventually.of_forall fun ε => ?_) (Eventually.of_forall fun _ => rfl)
  simp only [Function.comp_apply]
  ring

end GoemansWilliamsonCurve

end Cslib.Algorithms.Lean.MaxCut
