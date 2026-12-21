/-
Copyright (c) 2021 Sébastien Gouëzel, Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Sam
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite nets for unit spheres and operator norms

The unit ball in a finite-dimensional real normed space has a `1 / q`-net containing at most
`(2 * q + 1) ^ dim` points (`NormedSpace.exists_natInverseNet`), and for any `ε > 0` the unit
sphere has an internal `ε`-net of at most `(1 + 2 / ε) ^ dim` points
(`Cslib.ForMathlib.NormedSpace.exists_sphereNet`, [Vershynin2012], Lemma 5.2). On any sphere
`ε`-net, operator norms satisfy `‖T‖ ≤ C / (1 - ε)` (`ε < 1`, [Vershynin2012], Lemma 5.3) and, for
symmetric operators, quadratic-form discretization `‖T‖ ≤ C / (1 - 2 * ε)` (`ε < 1 / 2`,
[Vershynin2012], Lemma 5.4).

The net bounds specialize `Cslib.Metric.internalCoveringNumber_closedBall_toNat_le` and
`Cslib.Metric.packingNumber_closedBall_toNat_le`. The symmetric operator estimate uses Mathlib's
characterization of the norm of a symmetric operator by its Rayleigh quotients.

## Main results

* `NormedSpace.exists_natInverseNet`: a net of radius `1 / q` with `(2 * q + 1) ^ dim` centers.
* `Cslib.ForMathlib.NormedSpace.exists_sphereNet`: an internal `ε`-net of the unit sphere with
  at most `(1 + 2 / ε) ^ dim` points ([Vershynin2012], Lemma 5.2).
* `Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_sphere_net`,
  `Cslib.ForMathlib.ContinuousLinearMap.opNorm_sphere_net_bounds`: operator-norm discretization on
  a sphere `ε`-net ([Vershynin2012], Lemma 5.3).
* `Cslib.ForMathlib.ContinuousLinearMap.opNorm_le_of_quadratic_sphere_net`:
  quadratic-form net bound for symmetric operators ([Vershynin2012], Lemma 5.4).

## References

* [R. Vershynin, *Introduction to the non-asymptotic analysis of random matrices*][Vershynin2012],
  Section 5.2.2, Lemmas 5.2–5.4 (`arXiv:1011.3027v7`, pp. 8–9).
-/

public section

section

open Metric

namespace Cslib.ForMathlib.NormedSpace

/-- **Sphere `ε`-net cardinality bound** ([Vershynin2012], Lemma 5.2, p. 8): in any
finite-dimensional real normed space `E` of dimension `d`, for every `ε > 0`, the unit sphere
`{x : E | ‖x‖ = 1}` admits an internal `ε`-net `s : Finset E` with `∀ y ∈ s, ‖y‖ = 1` and
`(s.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E`. -/
theorem exists_sphereNet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset E, (s.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ E ∧
      (∀ y ∈ s, ‖y‖ = 1) ∧ ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε := by
  have hlt : Cslib.Metric.internalCoveringNumber (sphere (0 : E) 1) ε < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hε.le).trans_lt
      ((Cslib.Metric.packingNumber_mono sphere_subset_closedBall ε).trans_lt
        (Cslib.Metric.packingNumber_closedBall_lt_top (0 : E) zero_le_one hε))
  obtain ⟨s, hcard, hs, hcov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt
  refine ⟨s, ?_, fun y hy => by simpa only [mem_sphere, dist_zero_right] using hs y hy,
    fun x hx => ?_⟩
  · have hle : (s.card : ℝ) ≤
        ((Cslib.Metric.packingNumber (closedBall (0 : E) 1) ε).toNat : ℝ) := by
      exact_mod_cast (ENat.toNat_le_toNat
        (hcard.symm ▸ (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hε.le).trans
          (Cslib.Metric.packingNumber_mono sphere_subset_closedBall ε))
        (Cslib.Metric.packingNumber_closedBall_lt_top (0 : E) zero_le_one hε).ne)
    simpa only [mul_one] using hle.trans
      (Cslib.Metric.packingNumber_closedBall_toNat_le (0 : E) zero_le_one hε)
  · obtain ⟨y, hy, hxy⟩ := hcov x (by simpa only [mem_sphere, dist_zero_right] using hx)
    exact ⟨y, hy, by simpa only [dist_eq_norm] using hxy⟩

end Cslib.ForMathlib.NormedSpace

end

namespace NormedSpace

open Metric

/-- The unit ball has a net of radius `1 / q` with at most `(2 * q + 1) ^ dim` centers,
all of which belong to the unit ball. -/
theorem exists_natInverseNet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℕ) (hq : 0 < q) :
    ∃ s : Finset E, s.card ≤ (2 * q + 1) ^ Module.finrank ℝ E ∧
      (∀ x ∈ s, ‖x‖ ≤ 1) ∧ ∀ x, ‖x‖ ≤ 1 → ∃ y ∈ s, ‖x - y‖ ≤ (1 : ℝ) / q := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hε : (0 : ℝ) < 1 / q := one_div_pos.mpr hq'
  have hlt : Cslib.Metric.internalCoveringNumber (closedBall (0 : E) 1) (1 / q) < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hε.le).trans_lt
      (Cslib.Metric.packingNumber_closedBall_lt_top (0 : E) zero_le_one hε)
  obtain ⟨s, hcard, hs, hcov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt
  refine ⟨s, ?_, fun x hx => by simpa only [mem_closedBall, dist_zero_right] using hs x hx,
    fun x hx => ?_⟩
  · have hbound := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le (0 : E) zero_le_one hε
    rw [← hcard, ENat.toNat_natCast] at hbound
    have hbase : 1 + 2 * (1 : ℝ) / (1 / (q : ℝ)) = ((2 * q + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [hbase] at hbound
    exact_mod_cast hbound
  · obtain ⟨y, hy, hxy⟩ := hcov x (by simpa only [mem_closedBall, dist_zero_right] using hx)
    exact ⟨y, hy, by simpa only [dist_eq_norm] using hxy⟩

end NormedSpace

section

open ContinuousLinearMap

namespace Cslib.ForMathlib.ContinuousLinearMap

private lemma sphereNet_eps_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (s : Finset E) {ε : ℝ}
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε) : 0 ≤ ε := by
  obtain ⟨u₀, hu₀⟩ :=
    (NormedSpace.sphere_nonempty.2 zero_le_one : (Metric.sphere (0 : E) 1).Nonempty)
  rw [Metric.mem_sphere, dist_zero_right] at hu₀
  obtain ⟨y₀, _, hy₀⟩ := hnet u₀ hu₀
  exact (norm_nonneg _).trans hy₀

private lemma opNorm_zero_of_subsingleton {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton E] (T : E →L[ℝ] F) : ‖T‖ = 0 := by
  have hT0 : T = 0 := ContinuousLinearMap.ext fun x => by
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  rw [hT0, norm_zero]

/-- **Operator-norm discretization on a sphere `ε`-net** ([Vershynin2012], Lemma 5.3, p. 8): if
`s` is an `ε`-net of the unit sphere `{x : E | ‖x‖ = 1}` with `ε < 1` and `‖T y‖ ≤ C` for all
`y ∈ s` (`0 ≤ C`), then `‖T‖ ≤ C / (1 - ε)`. -/
theorem opNorm_le_of_sphere_net {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (s : Finset E)
    {ε C : ℝ} (hε' : ε < 1) (hC : 0 ≤ C)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, ‖T y‖ ≤ C) : ‖T‖ ≤ C / (1 - ε) := by
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε'
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [opNorm_zero_of_subsingleton T]
    exact div_nonneg hC h1mε.le
  have hε0 : 0 ≤ ε := sphereNet_eps_nonneg s hnet
  have hstep : ‖T‖ ≤ C + ε * ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun x => ?_
    by_cases hx : x = 0
    · simp [hx]
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
    obtain ⟨y, hy, huy⟩ := hnet u hu
    have hTu : ‖T u‖ ≤ C + ε * ‖T‖ := by
      calc ‖T u‖ = ‖T y + T (u - y)‖ := by rw [← map_add, add_sub_cancel]
        _ ≤ ‖T y‖ + ‖T (u - y)‖ := norm_add_le _ _
        _ ≤ C + ‖T‖ * ‖u - y‖ := add_le_add (hbound y hy) (T.le_opNorm _)
        _ ≤ C + ‖T‖ * ε := by gcongr
        _ = C + ε * ‖T‖ := by ring
    have hscale : ‖T x‖ = ‖x‖ * ‖T u‖ := by
      have hxnorm : x = ‖x‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
      conv_lhs => rw [hxnorm, map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
    rw [hscale, mul_comm]
    exact mul_le_mul_of_nonneg_right hTu (norm_nonneg x)
  exact (le_div_iff₀ h1mε).2 (by nlinarith)

/-- **Two-sided operator-norm discretization on a sphere `ε`-net** ([Vershynin2012], Lemma 5.3,
p. 8): for any `ε`-net `s` of the unit sphere (`∀ y ∈ s, ‖y‖ ≤ 1`, `ε < 1`),
`sSup ((fun y => ‖T y‖) '' (s : Set E)) ≤ ‖T‖ ≤ (1 - ε)⁻¹ * sSup ((fun y => ‖T y‖) '' (s : Set E))`.
-/
theorem opNorm_sphere_net_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (s : Finset E)
    {ε : ℝ} (hε' : ε < 1)
    (hs : ∀ y ∈ s, ‖y‖ ≤ 1)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε) :
    sSup ((fun y => ‖T y‖) '' (s : Set E)) ≤ ‖T‖ ∧
      ‖T‖ ≤ (1 - ε)⁻¹ * sSup ((fun y => ‖T y‖) '' (s : Set E)) := by
  let S : Set ℝ := (fun y => ‖T y‖) '' (s : Set E)
  have hS_bdd : BddAbove S := (s.finite_toSet.image _).bddAbove
  have hM_nn : 0 ≤ sSup S := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp [S]
    · exact (norm_nonneg (T y)).trans (le_csSup hS_bdd ⟨y, hy, rfl⟩)
  refine ⟨?_, ?_⟩
  · rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp [norm_nonneg]
    · refine csSup_le ⟨‖T y‖, y, hy, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact T.unit_le_opNorm z (hs z hz)
  · rw [inv_mul_eq_div]
    exact opNorm_le_of_sphere_net T s hε' hM_nn hnet fun z hz =>
      le_csSup hS_bdd ⟨z, hz, rfl⟩

/-- **Quadratic-form discretization on a sphere `ε`-net** ([Vershynin2012], Lemma 5.4, pp. 8–9):
for a symmetric operator `T` and an `ε`-net `s` of the unit sphere (`ε < 1 / 2`), bounding
`|inner ℝ (T y) y| ≤ C` on `s` yields `‖T‖ ≤ C / (1 - 2 * ε)`.
(Note: [Vershynin2012], Lemma 5.4 prints `ε ∈ [0, 1)`, which is tightened here to `ε < 1 / 2` so
`1 - 2 * ε > 0`.) -/
theorem opNorm_le_of_quadratic_sphere_net {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hT : T.IsSymmetric) (s : Finset E)
    {ε C : ℝ} (hε' : ε < 1 / 2) (hC : 0 ≤ C)
    (hnet : ∀ x : E, ‖x‖ = 1 → ∃ y ∈ s, ‖x - y‖ ≤ ε)
    (hbound : ∀ y ∈ s, |inner ℝ (T y) y| ≤ C) : ‖T‖ ≤ C / (1 - 2 * ε) := by
  have h1m2ε : 0 < 1 - 2 * ε := by linarith
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [opNorm_zero_of_subsingleton T]
    exact div_nonneg hC h1m2ε.le
  have hε0 : 0 ≤ ε := sphereNet_eps_nonneg s hnet
  rcases (norm_nonneg T).eq_or_lt' with hT0 | hTpos
  · exact hT0 ▸ div_nonneg hC h1m2ε.le
  refine (le_div_iff₀ h1m2ε).2 (le_of_forall_pos_le_add fun δ hδ => ?_)
  set η : ℝ := min (‖T‖ / 2) (min (δ / 8) (δ ^ 2 / (32 * ‖T‖)))
  have hηpos : 0 < η := by positivity
  have hlt : ‖T‖ - η < ⨆ x, |T.rayleighQuotient x| := by
    rw [← T.norm_eq_iSup_rayleighQuotient hT]
    linarith
  obtain ⟨x, hxlt⟩ := (lt_ciSup_iff T.bddAbove_rayleighQuotient).mp hlt
  have hx : x ≠ 0 := fun hx0 => by
    simp only [hx0, rayleighQuotient_apply_zero, abs_zero] at hxlt
    linarith [min_le_left (‖T‖ / 2) (min (δ / 8) (δ ^ 2 / (32 * ‖T‖)))]
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hx
  have hqu : ‖T‖ - η < |inner ℝ (T u) u| := by
    rw [← T.rayleigh_smul x (inv_ne_zero (norm_ne_zero_iff.mpr hx))] at hxlt
    change ‖T‖ - η < |T.rayleighQuotient u| at hxlt
    simpa only [rayleighQuotient, reApplyInnerSelf_apply, RCLike.re_to_real, hu, one_pow,
      div_one] using hxlt
  let σ : ℝ := if 0 ≤ inner ℝ (T u) u then 1 else -1
  have hσ_abs : |σ| = 1 := by
    dsimp [σ]
    split_ifs <;> norm_num
  have hSu_gt : ‖T‖ - η < σ * inner ℝ (T u) u := by
    dsimp [σ]
    split_ifs with hsign
    · simpa [abs_of_nonneg hsign] using hqu
    · simpa [abs_of_neg (lt_of_not_ge hsign)] using hqu
  obtain ⟨y, hy, huy⟩ := hnet u hu
  let t : ℝ := inner ℝ u (y - u)
  let v : E := (y - u) - t • u
  have huv : inner ℝ u v = 0 := by
    simp only [v, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one, t, sub_self]
  have hyu_sq : t ^ 2 + ‖v‖ ^ 2 ≤ ε ^ 2 := by
    have hperp : inner ℝ (t • u) v = 0 := by simp [inner_smul_left, huv]
    calc t ^ 2 + ‖v‖ ^ 2 = ‖t • u‖ * ‖t • u‖ + ‖v‖ * ‖v‖ := by simp [norm_smul, hu, sq]
      _ = ‖t • u + v‖ * ‖t • u + v‖ :=
        (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp).symm
      _ = ‖u - y‖ ^ 2 := by rw [← sq, show t • u + v = -(u - y) by simp [v], norm_neg]
      _ ≤ ε ^ 2 := sq_le_sq' (by linarith [norm_nonneg (u - y)]) huy
  have ht_le : -ε ≤ t ∧ t ≤ ε := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖v‖]) hε0
  have hv_le : ‖v‖ ≤ ε := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg t]) hε0).2
  have hSu_err : ‖σ • T u - ‖T‖ • u‖ ≤ δ / 4 := by
    have hTu : ‖T u‖ ≤ ‖T‖ := by simpa [hu] using T.le_opNorm u
    have hη_sq : η ≤ δ ^ 2 / (32 * ‖T‖) := (min_le_right _ _).trans (min_le_right _ _)
    have h16 : 2 * ‖T‖ * (δ ^ 2 / (32 * ‖T‖)) = (δ / 4) ^ 2 := by
      field_simp
      ring
    have hsq : ‖σ • T u - ‖T‖ • u‖ ^ 2 ≤ (δ / 4) ^ 2 := by
      rw [norm_sub_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, hσ_abs, Real.norm_of_nonneg (norm_nonneg T), hu,
        one_mul, mul_one, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      nlinarith [norm_nonneg (T u)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hTy_eq : σ * inner ℝ (T y) y = (1 + t) ^ 2 * (σ * inner ℝ (T u) u) +
      2 * (1 + t) * inner ℝ (σ • T u - ‖T‖ • u) v + σ * inner ℝ (T v) v := by
    have hTuv : inner ℝ (T v) u = inner ℝ (T u) v := by
      rw [hT.apply_clm v u, real_inner_comm v (T u)]
    have hy_eq : y = (1 + t) • u + v := by
      simp only [v, add_smul, one_smul]
      abel
    have huv0 : inner ℝ (‖T‖ • u) v = 0 := by simp [inner_smul_left, huv]
    rw [hy_eq]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, inner_sub_left, hTuv, huv0]
    ring
  have hSy_le : σ * inner ℝ (T y) y ≤ C :=
    (le_abs_self _).trans <| by simpa only [abs_mul, hσ_abs, one_mul] using hbound y hy
  have h1_le : (1 + t) ^ 2 * ‖T‖ - 4 * η ≤ (1 + t) ^ 2 * (σ * inner ℝ (T u) u) := by
    have : (1 + t) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  have h2_le : -(δ / 2) ≤ 2 * (1 + t) * inner ℝ (σ • T u - ‖T‖ • u) v := by
    have hcs : |inner ℝ (σ • T u - ‖T‖ • u) v| ≤ (δ / 4) * (1 / 2) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hSu_err (by linarith) (norm_nonneg v) (by positivity))
    nlinarith [neg_abs_le (inner ℝ (σ • T u - ‖T‖ • u) v)]
  have h3_le : -(‖T‖ * ‖v‖ ^ 2) ≤ σ * inner ℝ (T v) v := by
    have hSv : |σ * inner ℝ (T v) v| ≤ ‖T‖ * ‖v‖ ^ 2 := by
      rw [abs_mul, hσ_abs, one_mul]
      exact (abs_real_inner_le_norm _ _).trans (by nlinarith [T.le_opNorm v, norm_nonneg v])
    linarith [neg_abs_le (σ * inner ℝ (T v) v)]
  have hfac : 0 ≤ 2 * (t + ε) * (1 + t - ε) + ε ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (by linarith)) (sq_nonneg ε)
  have hη_le : η ≤ δ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  nlinarith [norm_nonneg T]

end Cslib.ForMathlib.ContinuousLinearMap

end
