/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Monomial
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.PowerLog
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# The volume order of a function at a point

`HasVolumeOrder K w l m` says that on every sufficiently small ball about `w` the volume of
`{x | K x ≤ ε}` is bounded above and below by positive constants times
`ε ^ l * (-log ε) ^ (m - 1)` as `ε` decreases to zero. The constants may depend on the ball.
The power `l` is then the local learning coefficient, and the pair `(l, m)` is determined by
`K`, `w` and the volume.

## Main results

* `VolumeBounds.volumeExponent_eq` and `VolumeBounds.negPowerIntegral_eq_top` give the
  exponent on one ball and divergence of its negative moment at a positive exponent.
* `HasVolumeOrder.learningCoeff_eq`, `HasVolumeOrder.unique`.
* `tendsto_absMonomial_volume`: for a monomial `∏ i, |x i| ^ a i` with all `a i > 0`, on the
  ball of radius `r` about the origin, the volume divided by `ε ^ l * (-log ε) ^ k` converges,
  where `l` is the least `(a i)⁻¹` and `k + 1` is the number of indices attaining it. The limit
  is given explicitly.
* `volumeBounds_absMonomial`, `hasVolumeOrder_absMonomial`: the order of a monomial is `(l, k + 1)`.

## The proof for monomials

Divide each coordinate by the radius and add the coordinates to the product one at a time.
Compressing one coordinate by `exp (-u / aᵢ)` moves the level `exp (-t)` of the larger product to
`exp (-(t + u))`, and outside the compressed strip the new factor lies between `exp (-u)` and
`1`. The two resulting inequalities give the derivative of `exp (t / aᵢ)` times the volume at
level `exp (-t)` in terms of the volume for one coordinate fewer. Comparing growth rates then
gives the limit. A coordinate with the same rate raises the power of `t` by one, and a
coordinate with a faster rate multiplies the constant by `(1 - l * aᵢ)⁻¹`.

## What is not proved

This is a statement about volumes for the given measure. The multiplicity `m` is not identified
with the order of a pole, and the explicit formula is confined to monomials.
-/

public section

namespace Cslib.MachineLearning

open Filter MeasureTheory Metric Set Finset
open scoped Topology ENNReal
noncomputable section

variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]

/-- Two-sided power and logarithm bounds on a ball, with constants allowed to depend on it. -/
@[expose] def VolumeBounds (K : E → ℝ) (w : E) (r l : ℝ) (p : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ENNReal.ofReal (c * ε ^ l * (-Real.log ε) ^ p) ≤ sublevelVolume K w r ε ∧
    sublevelVolume K w r ε ≤ ENNReal.ofReal (C * ε ^ l * (-Real.log ε) ^ p)

/-- The local sublevel volume has power `l` and logarithmic multiplicity `m` if it is comparable
on every sufficiently small ball to `ε ^ l * (-log ε) ^ (m - 1)` as ε decreases to zero.
We record `0 ≤ l` explicitly. It also follows from the bounds since a negative power would force
the volume to grow without bound as the sublevel sets shrink. -/
@[expose] def HasVolumeOrder (K : E → ℝ) (w : E) (l : ℝ) (m : ℕ) : Prop :=
  0 ≤ l ∧ 0 < m ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, VolumeBounds K w r l (m - 1)

variable {K : E → ℝ} {w : E} {r l l' : ℝ} {m m' p : ℕ}

private theorem neglog_top : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private theorem slope_bound {c : ℝ} (hc : 0 < c) (l : ℝ) (p : ℕ) :
    Tendsto (fun ε : ℝ => Real.log (c * ε ^ l * (-Real.log ε) ^ p) / Real.log ε)
      (𝓝[>] 0) (𝓝 l) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp neglog_top
  have ht := ((Real.tendsto_log_nhdsGT_zero.const_div_atBot (Real.log c)).add_const l).sub
    (h.const_mul (p : ℝ))
  rw [zero_add, mul_zero, sub_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε h0 h1
  have he : 0 < ε := h0
  have hn := Real.log_neg he h1
  have hp := neg_pos.mpr hn
  simp only [Function.comp_apply, id_eq, Real.log_mul (by positivity : c * ε ^ l ≠ 0)
    (by positivity : (-Real.log ε) ^ p ≠ 0), Real.log_mul hc.ne' (Real.rpow_pos_of_pos he l).ne',
    Real.log_rpow he, Real.log_pow]
  field_simp [hn.ne]
  ring

/-- The power in a two-sided volume estimate is the volume exponent on that ball. -/
theorem VolumeBounds.volumeExponent_eq (h : VolumeBounds K w r l p) :
    volumeExponent K w r = l := by
  obtain ⟨c, C, hc, hcC, hv⟩ := h
  have hC := hc.trans_le hcC
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 < ε ∧ Real.log ε < 0 ∧
      c * ε ^ l * (-Real.log ε) ^ p ≤ (sublevelVolume K w r ε).toReal ∧
      (sublevelVolume K w r ε).toReal ≤ C * ε ^ l * (-Real.log ε) ^ p ∧
      sublevelVolume K w r ε ≠ ⊤ := by
    filter_upwards [hv, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
      with ε hε h0 h1
    have he : 0 < ε := h0
    have hn := Real.log_neg he h1
    have hp := neg_pos.mpr hn
    have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hε.2
    have hlo := ENNReal.toReal_mono hf hε.1
    rw [ENNReal.toReal_ofReal (by positivity)] at hlo
    exact ⟨he, hn, hlo, (ENNReal.le_ofReal_iff_toReal_le hf (by positivity)).mp hε.2, hf⟩
  have ht : Tendsto (fun ε => Real.log (sublevelVolume K w r ε).toReal / Real.log ε)
      (𝓝[>] 0) (𝓝 l) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (slope_bound hC l p) (slope_bound hc l p) ?_ ?_
    · filter_upwards [hs] with ε ⟨he, hn, hlo, hhi, _⟩
      have hp := neg_pos.mpr hn
      exact div_le_div_of_nonpos_of_le hn.le
        (Real.log_le_log (lt_of_lt_of_le (by positivity) hlo) hhi)
    · filter_upwards [hs] with ε ⟨he, hn, hlo, _, _⟩
      have hp := neg_pos.mpr hn
      exact div_le_div_of_nonpos_of_le hn.le (Real.log_le_log (by positivity) hlo)
  rw [Cslib.MachineLearning.volumeExponent_eq]
  apply Tendsto.liminf_eq
  apply (EReal.tendsto_coe.mpr ht).congr'
  filter_upwards [hs] with ε ⟨he, hn, hlo, _, hf⟩
  have hp := neg_pos.mpr hn
  have hv : 0 < (sublevelVolume K w r ε).toReal := lt_of_lt_of_le (by positivity) hlo
  rw [EReal.coe_div, ← ENNReal.log_ofReal_of_pos hv, ENNReal.ofReal_toReal hf]

/-- At a positive power in a two-sided volume estimate, the negative moment diverges. -/
theorem VolumeBounds.negPowerIntegral_eq_top (h : VolumeBounds K w r l p)
    (hK : AEMeasurable K (volume.restrict (ball w r))) (hl : 0 < l) :
    negPowerIntegral K w r l = ⊤ := by
  by_contra hn
  have ht := tendsto_rpow_neg_mul_sublevelVolume hK hl hn
  obtain ⟨c, C, hc, -, hv⟩ := h
  have hc' : 0 < ENNReal.ofReal c := ENNReal.ofReal_pos.mpr hc
  obtain ⟨ε, ⟨hs, hlo, _⟩, (he : 0 < ε), (hg : 1 ≤ -Real.log ε)⟩ :=
    (((ht.eventually_lt_const hc').and hv).and
      ((show ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
        (neglog_top.eventually (eventually_ge_atTop 1)))).exists
  apply (not_le.mpr hs)
  rw [ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos he]
  have hlower : ENNReal.ofReal (ε ^ l) * ENNReal.ofReal c ≤ sublevelVolume K w r ε := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    exact (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right
      (by positivity : 0 ≤ c * ε ^ l) (one_le_pow₀ hg))).trans hlo
  exact (ENNReal.inv_mul_cancel_left (by positivity : ENNReal.ofReal (ε ^ l) ≠ 0)
    ENNReal.ofReal_ne_top).ge.trans (mul_le_mul_right hlower _)

/-- The power of a local volume order is the learning coefficient. -/
theorem HasVolumeOrder.learningCoeff_eq (h : HasVolumeOrder K w l m) :
    learningCoeff K w = l := by
  exact tendsto_nhds_unique (tendsto_volumeExponent K w)
    (tendsto_const_nhds.congr' (h.2.2.mono fun _ h' => (h'.volumeExponent_eq).symm))

private theorem log_power_le {q : ℕ} (h : VolumeBounds K w r l p)
    (h' : VolumeBounds K w r l q) : p ≤ q := by
  obtain ⟨c, _, hc, _, hv⟩ := h
  obtain ⟨d, C, hd, hdC, hw⟩ := h'
  have hC := hd.trans_le hdC
  by_contra! hlt
  obtain ⟨ε, ⟨hlo, _⟩, ⟨_, hhi⟩, h0, h1, h2⟩ :=
    (hv.and (hw.and ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
      ((neglog_top.eventually (eventually_gt_atTop 1)).and
        (neglog_top.eventually (eventually_gt_atTop (C / c))))))).exists
  change 1 < -Real.log ε at h1
  have hp := zero_lt_one.trans h1
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlo.trans hhi)
  have hpow := pow_le_pow_right₀ h1.le (show q + 1 ≤ p from hlt)
  have hgt : C < c * (-Real.log ε) := (div_lt_iff₀' hc).mp h2
  apply (not_lt_of_ge hh)
  calc
    _ < c * (-Real.log ε) * ε ^ l * (-Real.log ε) ^ q := by gcongr
    _ = c * ε ^ l * (-Real.log ε) ^ (q + 1) := by ring
    _ ≤ _ := by gcongr

/-- Both parameters are determined by the loss, point and volume. -/
theorem HasVolumeOrder.unique (h : HasVolumeOrder K w l m) (h' : HasVolumeOrder K w l' m') :
    l = l' ∧ m = m' := by
  have he := EReal.coe_eq_coe_iff.mp (h.learningCoeff_eq.symm.trans h'.learningCoeff_eq)
  subst l'
  obtain ⟨_, hr, hr'⟩ := (h.2.2.and h'.2.2).exists
  have eq := le_antisymm (log_power_le hr hr') (log_power_le hr' hr)
  exact ⟨rfl, by have := h.2.1; have := h'.2.1; omega⟩

variable {ι : Type*} [Fintype ι] {a : ι → ℝ}
open Real

private def weightProd (a : ι → ℝ) (r : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  ∏ i ∈ s, (|x i| / r) ^ a i

private def level (a : ι → ℝ) (r : ℝ) (s : Finset ι) (n : ℝ) : Set (ι → ℝ) :=
  ball 0 r ∩ {x | weightProd a r s x ≤ exp (-(n : ℝ))}

private def tailMass (a : ι → ℝ) (r : ℝ) (s : Finset ι) (n : ℝ) : ℝ :=
  volume.real (level a r s n)

private theorem cube_mem (hr : 0 < r) (x : ι → ℝ) :
    x ∈ ball 0 r ↔ ∀ i, |x i| < r := by
  simp [ball_pi _ hr, Set.mem_pi]

private theorem level_fin (a : ι → ℝ) (r : ℝ) (s : Finset ι) (n : ℝ) :
    volume (level a r s n) ≠ ⊤ :=
  (measure_mono (show level a r s n ⊆ ball 0 r from inter_subset_left)).trans_lt
    measure_ball_lt_top |>.ne

private theorem level_meas (ha : ∀ i, 0 < a i) (r : ℝ) (s : Finset ι) (n : ℝ) :
    MeasurableSet (level a r s n) := by
  refine measurableSet_ball.inter (measurableSet_le (Continuous.measurable ?_) measurable_const)
  unfold weightProd
  exact continuous_finsetProd _ fun i _ =>
    ((show Continuous (fun x : ι → ℝ => x i) from continuous_apply i).abs.div_const r).rpow_const
      fun _ => Or.inr (ha i).le

/- Compress one coordinate by exp (-u/aᵢ). This raises the threshold parameter by u
if that coordinate occurs in the product. In either case the determinant is exp (-u/aᵢ). -/
private theorem inner_tailMass [DecidableEq ι] (ha : ∀ i, 0 < a i) (hr : 0 < r)
    (s : Finset ι) (i : ι) (n : ℝ) {u : ℝ} (hu : 0 < u) :
    volume.real (level a r s (if i ∈ s then n + u else n) ∩
      {x | |x i| < exp (-(a i)⁻¹ * u) * r}) = exp (-(a i)⁻¹ * u) * tailMass a r s n := by
  let b := exp (-(a i)⁻¹ * u)
  have hb : 0 < b := exp_pos _
  have hb1 : b < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr (ha i))) hu)
  let D (j : ι) := if j = i then b else (1 : ℝ)
  let A := Matrix.diagonal D
  have hd : A.det = b := by simp [A, Matrix.det_diagonal, D]
  let T := level a r s (if i ∈ s then n + u else n) ∩ {x | |x i| < b * r}
  have hp : A.mulVecLin ⁻¹' T = level a r s n := by
    ext x
    let y := fun j => D j * x j
    have hy : |y i| = b * |x i| := by simp [y, D, abs_mul, abs_of_pos hb]
    have he (j) (hj : j ≠ i) : y j = x j := by simp [y, D, hj]
    have hball : y ∈ ball 0 r ∧ |y i| < b * r ↔ x ∈ ball 0 r := by
      rw [cube_mem hr, cube_mem hr, hy, mul_lt_mul_iff_right₀ hb]
      constructor
      · rintro ⟨h, h'⟩ j
        by_cases hj : j = i
        · exact hj.symm ▸ h'
        · rw [← he j hj]
          exact h j
      · intro hx
        refine ⟨fun j => ?_, hx i⟩
        by_cases hj : j = i
        · rw [hj, hy]
          exact (mul_lt_mul_of_pos_left (hx i) hb).trans (mul_lt_of_lt_one_left hr hb1)
        · rw [he j hj]
          exact hx j
    simp only [A, Matrix.mulVecLin_diagonal, Set.mem_preimage]
    change (y ∈ ball 0 r ∧ weightProd a r s y ≤ _) ∧ |y i| < b * r ↔
      x ∈ ball 0 r ∧ weightProd a r s x ≤ _
    rw [and_right_comm, hball]
    have her (u : Finset ι) (hu : i ∉ u) : weightProd a r u y = weightProd a r u x :=
      Finset.prod_congr rfl fun j hj => by rw [he j (by rintro rfl; contradiction)]
    split
    · rename_i hi
      have hb' : b ^ a i = exp (-u) := by
        rw [show b = exp (-(a i)⁻¹ * u) from rfl, ← exp_mul, neg_mul, neg_mul,
          mul_right_comm, inv_mul_cancel₀ (ha i).ne', one_mul]
      have hw : weightProd a r s y = exp (-u) * weightProd a r s x := by
        unfold weightProd
        rw [← Finset.mul_prod_erase s _ hi,
          ← Finset.mul_prod_erase s (fun j => (|x j| / r) ^ a j) hi,
          hy, mul_div_assoc, Real.mul_rpow hb.le (by positivity), hb', mul_assoc]
        rw [show (∏ j ∈ s.erase i, (|y j| / r) ^ a j) = _ from her _ (notMem_erase _ _)]
        rfl
      rw [hw, neg_add_rev, exp_add, mul_le_mul_iff_right₀ (exp_pos _)]
    · rename_i hi
      rw [her s hi]
  have h := congrArg (fun μ : Measure (ι → ℝ) => μ T)
    (Real.smul_map_diagonal_volume_pi (show A.det ≠ 0 by rw [hd]; exact hb.ne'))
  rw [_root_.smul_apply, smul_eq_mul, hd, abs_of_pos hb,
    Measure.map_apply (LinearMap.continuous_on_pi _).measurable
      ((level_meas ha _ _ _).inter (measurableSet_lt (continuous_apply i).abs.measurable
        measurable_const)), hp] at h
  have ht := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le] at ht
  exact ht.symm

private theorem level_insert [DecidableEq ι] (ha : ∀ i, 0 < a i) (hr : 0 < r)
    {s : Finset ι} {i : ι} (hi : i ∉ s) (n : ℝ) :
    level a r s n ⊆ level a r (insert i s) n := by
  rintro x ⟨hx, h⟩
  refine ⟨hx, le_trans ?_ (show weightProd a r s x ≤ _ from h)⟩
  unfold weightProd
  rw [prod_insert hi]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity)
    ((div_le_one hr).mpr ((cube_mem hr x).mp hx i).le) (ha i).le)

/- The outer strip lies between consecutive levels of the smaller product. Keep its
width factor on both sides, so that the two difference quotients have the same limit. -/
private theorem tailMass_step [DecidableEq ι] (ha : ∀ i, 0 < a i) (hr : 0 < r)
    {s : Finset ι} {i : ι} (hi : i ∉ s) (n u : ℝ) (hu' : 0 < u) :
    let b := exp (-(a i)⁻¹ * u)
    let M := tailMass a r (insert i s)
    b * M n + (1 - b) * tailMass a r s (n + u) ≤ M (n + u) ∧
    M (n + u) ≤ b * M n + (1 - b) * tailMass a r s n := by
  intro b M
  let T := {x : ι → ℝ | |x i| < b * r}
  have ht : MeasurableSet T :=
    measurableSet_lt (continuous_apply i).abs.measurable measurable_const
  have h1 := measureReal_sdiff_add_inter ht (level_fin a r (insert i s) (n + u))
  have h2 := measureReal_sdiff_add_inter ht (level_fin a r s (n + u))
  have eq1 := inner_tailMass ha hr (insert i s) i n hu'
  have eq2 := inner_tailMass ha hr s i (n + u) hu'
  rw [ite_eq_left (mem_insert_self ..)] at eq1
  rw [ite_eq_right hi] at eq2
  rw [eq1] at h1
  rw [eq2] at h2
  have hl := measureReal_mono (Set.sdiff_subset_sdiff_left (t := T) (level_insert ha hr hi (n + u)))
    (measure_ne_top_of_subset Set.sdiff_subset (level_fin a r (insert i s) (n + u)))
  have hu : level a r (insert i s) (n + u) \ T ⊆ level a r s n \ T := by
    rintro x ⟨⟨hx, hx'⟩, hxT⟩
    refine ⟨⟨hx, ?_⟩, hxT⟩
    have hle : b ≤ |x i| / r := (le_div_iff₀ hr).mpr (not_lt.mp hxT)
    have hb : b ^ a i = exp (-u) := by
      unfold b
      rw [← exp_mul, neg_mul, neg_mul, mul_right_comm, inv_mul_cancel₀ (ha i).ne', one_mul]
    have hw : exp (-u) ≤ (|x i| / r) ^ a i :=
      hb ▸ Real.rpow_le_rpow (exp_pos _).le hle (ha i).le
    change weightProd a r (insert i s) x ≤ exp _ at hx'
    rw [weightProd, prod_insert hi, neg_add_rev, exp_add] at hx'
    exact (mul_le_mul_iff_right₀ (exp_pos (-u))).mp
      ((mul_le_mul_of_nonneg_right hw (by unfold weightProd; positivity)).trans hx')
  have hh := measureReal_mono hu (measure_ne_top_of_subset Set.sdiff_subset (level_fin a r s n))
  change volume.real _ + b * M n = M (n + u) at h1
  change volume.real _ + b * tailMass a r s (n + u) = tailMass a r s (n + u) at h2
  have h3 := measureReal_sdiff_add_inter ht (level_fin a r s n)
  have eq3 := inner_tailMass ha hr s i n hu'
  rw [ite_eq_right hi] at eq3
  rw [eq3] at h3
  change volume.real _ + b * tailMass a r s n = tailMass a r s n at h3
  constructor <;> linarith only [h1, h2, h3, hl, hh]

private theorem strip_diff [DecidableEq ι] (ha : ∀ i, 0 < a i) (hr : 0 < r)
    {s : Finset ι} {i : ι} (hi : i ∉ s) {t u : ℝ} (htu : t < u) :
    let e (v : ℝ) := exp ((a i)⁻¹ * v)
    let F (v : ℝ) := e v * tailMass a r (insert i s) v
    let g := tailMass a r s
    (e u - e t) * g u ≤ F u - F t ∧ F u - F t ≤ (e u - e t) * g t := by
  intro e F g
  let b := exp (-(a i)⁻¹ * (u - t))
  have he : e u * b = e t := by unfold e b; rw [← exp_add]; congr 1; ring
  have h := tailMass_step ha hr hi t (u - t) (sub_pos.mpr htu)
  dsimp only at h
  rw [add_sub_cancel] at h
  have h1 := mul_le_mul_of_nonneg_left h.1 (show 0 ≤ e u from (exp_pos _).le)
  have h2 := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ e u from (exp_pos _).le)
  unfold F g
  rw [← he]
  unfold b
  constructor <;> linarith only [h1, h2]

private theorem derivative_from_strips {e f g : ℝ → ℝ} {t d : ℝ}
    (he : HasDerivAt e d t) (hg : ContinuousAt g t)
    (h : ∀ x y, x < y →
      (e y - e x) * g y ≤ f y - f x ∧ f y - f x ≤ (e y - e x) * g x) :
    HasDerivAt f (d * g t) t := by
  rw [hasDerivAt_iff_tendsto_slope_left_right] at he ⊢
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (he.1.mul_const (g t))
      (he.1.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, slope_def_field, div_mul_eq_mul_div]
      exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr (le_of_lt hx))
        (by linarith only [(h x t hx).1])
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field, slope_def_field, div_mul_eq_mul_div]
      exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr (le_of_lt hx))
        (by linarith only [(h x t hx).2])
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (he.2.mul (hg.tendsto.mono_left nhdsWithin_le_nhds)) (he.2.mul_const (g t)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, slope_def_field, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (h t y hy).1 (sub_nonneg.mpr (le_of_lt hy))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, slope_def_field, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (h t y hy).2 (sub_nonneg.mpr (le_of_lt hy))

private theorem deriv_tail [DecidableEq ι] (ha : ∀ i, 0 < a i) (hr : 0 < r)
    {s : Finset ι} {i : ι} (hi : i ∉ s) {t : ℝ} (hg : ContinuousAt (tailMass a r s) t) :
    HasDerivAt (fun x => exp ((a i)⁻¹ * x) * tailMass a r (insert i s) x)
      (exp ((a i)⁻¹ * t) * (a i)⁻¹ * tailMass a r s t) t := by
  have he := ((hasDerivAt_id' t).const_mul (a i)⁻¹).exp
  rw [mul_one] at he
  exact derivative_from_strips he hg fun _ _ h => strip_diff ha hr hi h

private def tailLimit (f : ℝ → ℝ) (l : ℝ) (k : ℕ) (c : ℝ) : Prop :=
  Tendsto (fun t => exp (l * t) * f t / t ^ k) atTop (𝓝 c)

private theorem tail_zero (ha : ∀ i, 0 < a i) (hr : 0 < r) (s : Finset ι) :
    tailMass a r s 0 = (2 * r) ^ Fintype.card ι := by
  have he : level a r s 0 = ball 0 r := by
    refine Set.inter_eq_left.mpr ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, weightProd, neg_zero, exp_zero]
    refine Finset.prod_le_one₀ (fun i _ => by positivity) fun i _ =>
      Real.rpow_le_one (by positivity) ?_ (ha i).le
    exact (div_le_one hr).mpr ((cube_mem hr x).mp hx i).le
  rw [tailMass, Measure.real, he, ball_pi _ hr, volume_pi, Measure.pi_pi]
  simp [Real.volume_ball, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]

private theorem tail_singleton (ha : ∀ i, 0 < a i) (hr : 0 < r) (i : ι) {t : ℝ}
    (ht : 0 < t) :
    exp ((a i)⁻¹ * t) * tailMass a r {i} t = (2 * r) ^ Fintype.card ι := by
  classical
  have h (u : ℝ) (hu : 0 < u) : tailMass a r ∅ u = 0 := by
    simp [tailMass, level, weightProd, not_le.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hu))]
  have hb := (strip_diff ha hr (s := ∅) (i := i) (by simp) ht).1
  dsimp only at hb
  rw [h _ ht, tail_zero ha hr, mul_zero, mul_zero, exp_zero, one_mul] at hb
  apply le_antisymm _ (sub_nonneg.mp hb)
  have hc := ((tendsto_id'.mpr (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).const_mul
    (a i)⁻¹).rexp.mul_const ((2 * r) ^ Fintype.card ι)
  rw [mul_zero, exp_zero, one_mul] at hc
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht)] with u hu hut
  have he := (strip_diff ha hr (s := ∅) (i := i) (by simp) (show u < t from hut)).2
  dsimp only at he
  rw [h u hu, mul_zero] at he
  apply (sub_nonpos.mp he).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← tail_zero ha hr {i}]
  exact measureReal_mono (fun x hx =>
    ⟨hx.1, hx.2.trans (exp_le_exp.mpr (neg_le_neg (le_of_lt hu)))⟩) (level_fin _ _ _ _)

private theorem tail_cont (ha : ∀ i, 0 < a i) (hr : 0 < r) (s : Finset ι) {t : ℝ}
    (ht : 0 < t) : ContinuousAt (tailMass a r s) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [lt_mem_nhds ht] with u hu
    simp [tailMass, level, weightProd, not_le.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hu))]
  | @insert i s hi ih =>
    have hd := (deriv_tail ha hr hi ih).continuousAt
    have he : ContinuousAt (fun x : ℝ => exp ((a i)⁻¹ * x)) t := by fun_prop
    apply (hd.div he (exp_pos _).ne').congr
    exact Eventually.of_forall fun x => mul_div_cancel_left₀ _ (exp_pos _).ne'

private theorem level_limit (ha : ∀ i, 0 < a i)
    (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) (hr : 0 < r) :
    let k := #{i | (a i)⁻¹ = l} - 1
    tailLimit (tailMass a r Finset.univ) l k ((2 * r) ^ Fintype.card ι *
      (l ^ k / (k.factorial : ℝ)) * ∏ i with (a i)⁻¹ ≠ l, (1 - l * a i)⁻¹) := by
  classical
  obtain ⟨j, hj⟩ := hl.1
  change (a j)⁻¹ = l at hj
  let P (s : Finset ι) :=
    let k := (s.filter fun i => (a i)⁻¹ = l).card - 1
    tailLimit (tailMass a r s) l k ((2 * r) ^ Fintype.card ι *
      (l ^ k / (k.factorial : ℝ)) * ∏ i ∈ s with (a i)⁻¹ ≠ l, (1 - l * a i)⁻¹)
  have step (s : Finset ι) (h : j ∈ s) (ih : P s) (i : ι) (hi : i ∉ s) : P (insert i s) := by
    dsimp only [P, tailLimit] at ih ⊢
    have hd := (eventually_gt_atTop (0 : ℝ)).mono fun _ ht =>
      deriv_tail ha hr hi (tail_cont ha hr s ht)
    rw [Finset.filter_insert, Finset.filter_insert]
    rcases (hl.2 (Set.mem_range_self i)).eq_or_lt with he | he
    · have hp : 0 < (s.filter fun k => (a k)⁻¹ = l).card :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨h, hj⟩⟩
      rw [ite_eq_left he.symm, card_insert_of_notMem (by simp [hi]),
        ite_eq_right (not_not.mpr he.symm)]
      rw [show (s.filter fun k => (a k)⁻¹ = l).card + 1 - 1 =
        (s.filter fun k => (a k)⁻¹ = l).card - 1 + 1 by omega]
      rw [← he] at hd
      convert PowerLog.tendsto_of_eq_rate ih hd using 2
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [ite_eq_right he.ne', ite_eq_left he.ne', Finset.prod_insert (by simp [hi])]
      have heq : (1 - l * a i)⁻¹ = (a i)⁻¹ / ((a i)⁻¹ - l) := by
        have h0 := ha i
        rw [div_eq_mul_inv, ← mul_inv_rev, sub_mul, inv_mul_cancel₀ h0.ne']
      rw [heq]
      convert PowerLog.tendsto_of_lt_rate he ih hd using 2
      ring
  have go (s : Finset ι) : P (insert j s) := by
    induction s using Finset.induction_on with
    | empty =>
      have h := tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono
        fun _ ht => (tail_singleton ha hr j ht).symm)
      simpa [P, hj, tailLimit, Finset.filter_singleton] using h
    | @insert i s hi ih =>
      by_cases he : i = j
      · simpa [he] using ih
      rw [Finset.insert_comm]
      exact step _ (mem_insert_self ..) ih i (by simp [he, hi])
  simpa [P] using go Finset.univ

private theorem tail_link (a : ι → ℝ) (hr : 0 < r) (t : ℝ) :
    (sublevelVolume (absMonomial a) 0 r ((∏ i, r ^ a i) * exp (-t))).toReal =
      tailMass a r Finset.univ t := by
  have hB : 0 < ∏ i, r ^ a i := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos hr _
  unfold tailMass Measure.real sublevelVolume level
  congr 3
  ext x
  simp only [Set.mem_ofPred_eq, absMonomial_eq, weightProd, Real.div_rpow (abs_nonneg _) hr.le,
    Finset.prod_div_distrib, div_le_iff₀' hB]

/-- For a monomial with positive exponents, the volume of its sublevel set in the ball of radius
`r` about the origin, divided by `ε ^ l * (-log ε) ^ k`, converges to the constant shown. Here
`l` is the least reciprocal exponent and `k + 1` the number of coordinates attaining it. -/
theorem tendsto_absMonomial_volume (ha : ∀ i, 0 < a i)
    (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) (hr : 0 < r) :
    let k := #{i | (a i)⁻¹ = l} - 1
    Tendsto (fun ε : ℝ => (sublevelVolume (absMonomial a) 0 r ε).toReal /
      (ε ^ l * (-Real.log ε) ^ k)) (𝓝[>] 0)
      (𝓝 ((2 * r) ^ Fintype.card ι * r ^ (-(∑ i, a i) * l) *
        (l ^ k / (k.factorial : ℝ)) * ∏ i with (a i)⁻¹ ≠ l, (1 - l * a i)⁻¹)) := by
  intro k
  let B := ∏ i, r ^ a i
  have hB : 0 < B := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos hr _
  have h := PowerLog.tendsto_log_sub_log B (level_limit ha hl hr)
  have he : exp (-(l * log B)) = r ^ (-(∑ i, a i) * l) := by
    unfold B
    rw [← Real.rpow_sum_of_pos hr, log_rpow hr, rpow_def_of_pos hr]
    ring_nf
  rw [he] at h
  convert h.congr' (f₂ := fun ε : ℝ => (sublevelVolume (absMonomial a) 0 r ε).toReal /
      (ε ^ l * (-Real.log ε) ^ k)) ?_ using 2
  · ring
  filter_upwards [self_mem_nhdsWithin] with ε he'
  have heq : B * exp (-(log B - log ε)) = ε := by
    rw [neg_sub, exp_sub, exp_log (show 0 < ε from he'), exp_log hB]
    field_simp
  rw [← tail_link a hr, show (∏ i, r ^ a i) = B from rfl, heq]

/-- Two-sided bounds for the sublevel volume of a monomial on every ball about the origin, with
one logarithm for each coordinate attaining the least reciprocal exponent beyond the first. -/
theorem volumeBounds_absMonomial (ha : ∀ i, 0 < a i)
    (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) (hr : 0 < r) :
    VolumeBounds (absMonomial a) 0 r l (#{i | (a i)⁻¹ = l} - 1) := by
  let k := #{i | (a i)⁻¹ = l} - 1
  let D := (2 * r) ^ Fintype.card ι * r ^ (-(∑ i, a i) * l) *
    (l ^ k / (k.factorial : ℝ)) * ∏ i with (a i)⁻¹ ≠ l, (1 - l * a i)⁻¹
  have hp : 0 < l := by
    obtain ⟨j, hj⟩ := hl.1
    exact (inv_pos.mpr (ha j)).trans_eq hj
  have hg : 0 < ∏ i with (a i)⁻¹ ≠ l, (1 - l * a i)⁻¹ := by
    apply Finset.prod_pos
    intro i hi
    have he := hl.2 (show (a i)⁻¹ ∈ Set.range (fun j => (a j)⁻¹) from ⟨i, rfl⟩)
    have ht := mul_lt_mul_of_pos_right (lt_of_le_of_ne he (mem_filter.mp hi).2.symm) (ha i)
    rw [inv_mul_cancel₀ (ha i).ne'] at ht
    exact inv_pos.mpr (sub_pos.mpr ht)
  have hd : 0 < D := by unfold D; positivity
  have ht := tendsto_absMonomial_volume ha hl hr
  refine ⟨D / 2, 2 * D, by positivity, by linarith, ?_⟩
  filter_upwards [ht.eventually_const_lt (show D / 2 < D by linarith),
    ht.eventually_lt_const (show D < 2 * D by linarith), self_mem_nhdsWithin,
    neglog_top.eventually (eventually_gt_atTop 0)] with ε h1 h2 he hx
  have he' : 0 < ε := he
  change 0 < -log ε at hx
  have hs : 0 < ε ^ l * (-log ε) ^ k := by positivity
  have hf : sublevelVolume (absMonomial a) 0 r ε ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne
  have h := (lt_div_iff₀ hs).mp h1
  have h' := (div_lt_iff₀ hs).mp h2
  rw [← mul_assoc] at h h'
  have hlo := ENNReal.ofReal_le_ofReal h.le
  have hhi := ENNReal.ofReal_le_ofReal h'.le
  rw [ENNReal.ofReal_toReal hf] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- The logarithmic multiplicity counts the coordinates of largest exponent. -/
theorem hasVolumeOrder_absMonomial (ha : ∀ i, 0 < a i)
    (hl : IsLeast (Set.range fun i => (a i)⁻¹) l) :
    HasVolumeOrder (absMonomial a) 0 l #{i | (a i)⁻¹ = l} := by
  obtain ⟨j, hj⟩ := hl.1
  exact ⟨(inv_pos.mpr (ha j)).le.trans (le_of_eq hj),
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩,
    eventually_mem_nhdsWithin.mono fun _ hr => volumeBounds_absMonomial ha hl hr⟩

end

end Cslib.MachineLearning
