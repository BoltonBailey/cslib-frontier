/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The learning coefficient of products and sums in separate variables

For `K` on `E` and `L` on `F`, the product `E × F` carries the product distance, for which a
ball is a product of balls, and the product volume.

## Main results

* `learningCoeff_mul_separate`: if `K` is nonnegative almost everywhere near `w`, the
  coefficient of `K x * L y` at `(w, v)` is the smaller of the coefficients of `K` at `w` and
  `L` at `v`. No measurability is assumed. The sublevel set of the product is covered
  by finitely many products of sublevel sets, whose volumes multiply.
* `add_le_volumeExponent_add_separate`, `add_le_learningCoeff_add_separate`: for `K` and `L`
  nonnegative near the points, the exponent of `K x + L y` is at least the sum of the two.
* `volumeExponent_add_separate`, `learningCoeff_add_separate`: equality when the ratio
  `log (sublevelVolume K w r ε) / log ε` converges as `ε → 0` (on arbitrarily
  small balls for the local equality).

## Hypotheses

The volume exponent is a lower limit, and the inclusion of the sublevel set of a sum in a
product of sublevel sets gives one inequality only. Without a convergence hypothesis only the
inequality is proved.

The product rule and sum equalities use finite ball volumes (local finiteness for the local
results) and require `SFinite` for the second volume because the product measure is zero
without it. The product rule also requires positive volume on all balls of positive radius
about the two points.
-/

public section

namespace Cslib.MachineLearning

open Filter MeasureTheory
open scoped ENNReal Topology

variable {E F : Type*} [PseudoMetricSpace E] [MeasureSpace E] [PseudoMetricSpace F] [MeasureSpace F]
  {K : E → ℝ} {L : F → ℝ} {w : E} {v : F} {r : ℝ}

private theorem sublevel_ne_top (hw : volume (Metric.ball w r) ≠ ⊤) (K : E → ℝ) (ε : ℝ) :
    sublevelVolume K w r ε ≠ ⊤ :=
  ne_top_of_le_ne_top hw (measure_mono Set.inter_subset_left)

private theorem finite_small_balls [IsLocallyFiniteMeasure (volume : Measure E)] (w : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), volume (Metric.ball w t) ≠ ⊤ := by
  obtain ⟨ρ, hρ, hf⟩ := (volume.finiteAt_nhds w).exists_mem_basis Metric.nhds_basis_ball
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds hρ)] with t ht
  exact ((measure_mono (Metric.ball_subset_ball ht)).trans_lt hf).ne

private theorem positive_slice (K : E → ℝ) (hw : 0 < volume (Metric.ball w r)) :
    ∃ c : ℝ, 0 < c ∧ 0 < sublevelVolume K w r c := by
  by_contra! h
  have hz : volume (⋃ n : ℕ, Metric.ball w r ∩ {x | K x ≤ (n : ℝ) + 1}) = 0 :=
    measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h _ (by positivity))
  apply hw.not_ge
  refine (measure_mono ?_).trans hz.le
  intro x hx
  obtain ⟨n, hn⟩ := exists_nat_gt (K x)
  exact Set.mem_iUnion.mpr ⟨n, hx, hn.le.trans (le_add_of_nonneg_right zero_le_one)⟩

private theorem exponent_le_of_slice {M : F → ℝ} {c : ℝ} {d : ℝ≥0∞}
    (hc : 0 < c) (hd : 0 < d) (hf : d ≠ ⊤)
    (h : ∀ ε > 0, d * sublevelVolume K w r ε ≤ sublevelVolume M v r (c * ε)) :
    volumeExponent M v r ≤ volumeExponent K w r := by
  apply volumeExponent_le_of_sublevelVolume_le hc (ENNReal.inv_ne_top.mpr hd.ne')
  filter_upwards [self_mem_nhdsWithin] with ε he
  refine le_trans ?_ (mul_le_mul_right (h ε he) d⁻¹)
  rw [← mul_assoc, ENNReal.inv_mul_cancel hd.ne' hf, one_mul]

private theorem product_upper [SFinite (volume : Measure F)]
    (hw : 0 < volume (Metric.ball w r)) (hv : 0 < volume (Metric.ball v r))
    (hfw : volume (Metric.ball w r) ≠ ⊤) (hfv : volume (Metric.ball v r) ≠ ⊤)
    (hp : ∀ᵐ x ∂volume.restrict (Metric.ball w r), 0 ≤ K x) :
    volumeExponent (fun p : E × F => K p.1 * L p.2) (w, v) r ≤
      min (volumeExponent K w r) (volumeExponent L v r) := by
  let N := {x | ¬ 0 ≤ K x} ∩ Metric.ball w r
  have hn : volume N = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans (ae_iff.mp hp).le)
  have rect (a b : ℝ) (hb : 0 ≤ b) :
      sublevelVolume K w r a * sublevelVolume L v r b ≤
        sublevelVolume (fun p : E × F => K p.1 * L p.2) (w, v) r (a * b) := by
    rw [sublevelVolume, sublevelVolume, sublevelVolume, ← ball_prod_same,
      Measure.volume_eq_prod E F, ← measure_sdiff_null (s := Metric.ball w r ∩ _) hn,
      ← Measure.prod_prod]
    apply measure_mono
    rintro ⟨x, y⟩ ⟨⟨⟨hx, hk⟩, h⟩, hy, hl⟩
    have hx' : 0 ≤ K x := by_contra fun hneg => h ⟨hneg, hx⟩
    exact ⟨⟨hx, hy⟩, (mul_le_mul_of_nonneg_left hl hx').trans (mul_le_mul_of_nonneg_right hk hb)⟩
  obtain ⟨a, ha, hA⟩ := positive_slice K hw
  obtain ⟨b, hb, hB⟩ := positive_slice L hv
  refine le_min (exponent_le_of_slice hb hB (sublevel_ne_top hfv L b) ?_)
    (exponent_le_of_slice ha hA (sublevel_ne_top hfw K a) fun ε he => rect a ε he.le)
  intro ε _
  rw [mul_comm, mul_comm b]
  exact rect ε b hb.le

-- The endpoint indices leave one coordinate unrestricted.
private theorem grid_cover {x y h : ℝ} {n : ℕ} (hh : 0 < h) (h1 : h ≤ 1)
    (hxy : x * y ≤ h ^ (n + 1)) :
    ∃ j ≤ n, (j = 0 ∨ x ≤ h ^ j) ∧ (n - j = 0 ∨ y ≤ h ^ (n - j)) := by
  by_cases hx : x ≤ h ^ n
  · exact ⟨n, le_rfl, Or.inr hx, Or.inl (Nat.sub_self _)⟩
  have hex : ∃ i : ℕ, h ^ (i + 1) < x :=
    ⟨n, (pow_le_pow_of_le_one hh.le h1 (Nat.le_succ n)).trans_lt (lt_of_not_ge hx)⟩
  let j := Nat.find hex
  have hj : j ≤ n := Nat.find_min' hex
    ((pow_le_pow_of_le_one hh.le h1 (Nat.le_succ n)).trans_lt (lt_of_not_ge hx))
  refine ⟨j, hj, or_iff_not_imp_left.mpr fun hj0 => ?_, Or.inr ?_⟩
  · have hm := le_of_not_gt (Nat.find_min hex (show j - 1 < j by omega))
    rwa [Nat.sub_add_cancel (by omega)] at hm
  · by_contra! hy
    have hx' : h ^ (j + 1) < x := Nat.find_spec hex
    have hc := mul_lt_mul hx' hy.le (pow_pos hh _) ((pow_pos hh _).trans hx').le
    rw [← pow_add, show j + 1 + (n - j) = n + 1 by omega] at hc
    exact hxy.not_gt hc

private def gridSlice (K : E → ℝ) (w : E) (r h : ℝ) (j : ℕ) :=
  Metric.ball w r ∩ {x | j = 0 ∨ K x ≤ h ^ j}

private theorem gridSlice_bound {b h : ℝ} (hh : 0 < h)
    (hs : ∀ u : ℝ, 0 < u → u ≤ h → sublevelVolume K w r u ≤ ENNReal.ofReal (u ^ b))
    (h1 : h ≤ 1) (j : ℕ) :
    volume (gridSlice K w r h j) ≤
      max (volume (Metric.ball w r)) 1 * ENNReal.ofReal ((h ^ j) ^ b) := by
  by_cases hj : j = 0
  · simp [gridSlice, hj]
  simp only [gridSlice, hj, false_or]
  exact (hs _ (pow_pos hh j) (pow_le_of_le_one hh.le h1 hj)).trans
    (le_mul_of_one_le_left' (le_max_right _ _))

-- At mesh h each rectangle costs at most a fixed multiple of (h ^ n) ^ b.
private theorem grid_bound [SFinite (volume : Measure F)] {b h : ℝ} (hh : 0 < h) (h1 : h ≤ 1)
    (hk : ∀ u : ℝ, 0 < u → u ≤ h → sublevelVolume K w r u ≤ ENNReal.ofReal (u ^ b))
    (hl : ∀ u : ℝ, 0 < u → u ≤ h → sublevelVolume L v r u ≤ ENNReal.ofReal (u ^ b))
    (n : ℕ) :
    sublevelVolume (fun p : E × F => K p.1 * L p.2) (w, v) r (h ^ (n + 1)) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * (max (volume (Metric.ball w r)) 1 *
        max (volume (Metric.ball v r)) 1) * ENNReal.ofReal ((h ^ n) ^ b) := by
  let rect (j : ℕ) := gridSlice K w r h j ×ˢ gridSlice L v r h (n - j)
  rw [sublevelVolume, ← ball_prod_same, Measure.volume_eq_prod E F]
  refine (measure_mono ?_).trans
    ((measure_biUnion_finset_le (Finset.range (n + 1)) rect).trans ?_)
  · rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hxy⟩
    obtain ⟨j, hj, hk', hl'⟩ := grid_cover (x := K x) (y := L y) hh h1 hxy
    exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      ⟨hx, hk'⟩, hy, hl'⟩
  conv_rhs => rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_range (n + 1), ← Finset.sum_const]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold rect
  rw [Measure.prod_prod]
  refine (mul_le_mul' (gridSlice_bound hh hk h1 j) (gridSlice_bound hh hl h1 (n - j))).trans ?_
  rw [mul_mul_mul_comm, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity), ← pow_add, Nat.add_sub_of_le hj']

private theorem product_lower [SFinite (volume : Measure F)]
    (hw : volume (Metric.ball w r) ≠ ⊤) (hv : volume (Metric.ball v r) ≠ ⊤)
    {a : ℝ} (ha : (a : EReal) < volumeExponent K w r)
    (ha' : (a : EReal) < volumeExponent L v r) :
    (a : EReal) ≤ volumeExponent (fun p : E × F => K p.1 * L p.2) (w, v) r := by
  apply le_volumeExponent_of_eventually_le
  obtain ⟨b, hab, hb⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_min ha ha')
  have hab' := EReal.coe_lt_coe_iff.1 hab
  -- Choose the grid size once, so b * n / (n + 1) still exceeds a.
  obtain ⟨n, hn⟩ := exists_nat_gt (a / (b - a))
  let d : ℝ := 1 / (n + 1 : ℕ)
  have hd : 0 < d := by unfold d; positivity
  have hn' : a < d * n * b := by
    have hx := (div_lt_iff₀ (sub_pos.mpr hab')).mp hn
    unfold d
    push_cast
    rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨hk, hl⟩ := lt_min_iff.mp hb
  obtain ⟨u, hu, hK⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_sublevelVolume_lt_of_lt_volumeExponent hk)
  obtain ⟨v', hv', hL⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_sublevelVolume_lt_of_lt_volumeExponent hl)
  have hroot := (Real.continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [Real.zero_rpow hd.ne'] at hroot
  have hf : ((n + 1 : ℕ) : ℝ≥0∞) * (max (volume (Metric.ball w r)) 1 *
      max (volume (Metric.ball v r)) 1) ≠ ⊤ := by finiteness
  filter_upwards [hroot.eventually (Iio_mem_nhds (lt_min zero_lt_one (lt_min hu hv'))),
    self_mem_nhdsWithin, eventually_const_mul_rpow_lt hf hn'] with ε h he hc
  have he' : 0 < ε := he
  obtain ⟨h1, h23⟩ := lt_min_iff.mp (show ε ^ d < min 1 (min u v') from h)
  obtain ⟨h2, h3⟩ := lt_min_iff.mp h23
  have ht := grid_bound (K := K) (L := L) (w := w) (v := v) (r := r) (b := b)
    (Real.rpow_pos_of_pos he' d) h1.le (fun _ h hu => (hK ⟨h, hu.trans_lt h2⟩).le)
    (fun _ h hv => (hL ⟨h, hv.trans_lt h3⟩).le) n
  rw [← Real.rpow_mul_natCast he'.le, show d * (n + 1 : ℕ) = 1 by
    exact one_div_mul_cancel (by positivity), Real.rpow_one] at ht
  rw [Real.rpow_mul he'.le, Real.rpow_mul_natCast he'.le] at hc
  exact ht.trans hc.le

/-- The coefficient of a product in separate variables is the smaller of the two coefficients,
when the first factor is almost everywhere nonnegative near its point. The second factor may
change sign, and neither factor need be measurable. -/
theorem learningCoeff_mul_separate
    [IsLocallyFiniteMeasure (volume : Measure E)] [IsLocallyFiniteMeasure (volume : Measure F)]
    [SFinite (volume : Measure F)]
    (hw : ∀ δ > 0, 0 < volume (Metric.ball w δ))
    (hv : ∀ δ > 0, 0 < volume (Metric.ball v δ))
    (hr : 0 < r)
    (hp : ∀ᵐ x ∂volume.restrict (Metric.ball w r), 0 ≤ K x) :
    learningCoeff (fun p : E × F => K p.1 * L p.2) (w, v) =
      min (learningCoeff K w) (learningCoeff L v) := by
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto (tendsto_volumeExponent _ _)
      ((tendsto_volumeExponent K w).min (tendsto_volumeExponent L v)) ?_
    filter_upwards [ht, finite_small_balls w, finite_small_balls v,
      nhdsWithin_le_nhds (Iic_mem_nhds hr)] with t ht' hfw hfv htr
    exact product_upper (hw t ht') (hv t ht') hfw hfv
      (ae_mono (Measure.restrict_mono (Metric.ball_subset_ball htr) le_rfl) hp)
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha => ?_
    obtain ⟨hk, hl⟩ := lt_min_iff.mp ha
    have h := ((tendsto_volumeExponent K w).eventually (Ioi_mem_nhds hk)).and
      ((tendsto_volumeExponent L v).eventually (Ioi_mem_nhds hl))
    obtain ⟨t, ht, hfw, hfv, hk', hl'⟩ := (ht.and
      ((finite_small_balls w).and ((finite_small_balls v).and h))).exists
    exact (product_lower hfw hfv hk' hl').trans (volumeExponent_le_learningCoeff _ _ ht)


private theorem log_mul_div {x y : ℝ≥0∞} {d : ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hd : d < 0) :
    (x * y).log / (d : EReal) = x.log / (d : EReal) + y.log / (d : EReal) := by
  have h : (d : EReal) < 0 := by exact_mod_cast hd
  have hx' := mt ENNReal.log_eq_top_iff.mp hx
  have hy' := mt ENNReal.log_eq_top_iff.mp hy
  rw [ENNReal.log_mul_add]
  generalize x.log = a at *
  generalize y.log = b at *
  induction a <;> induction b <;>
    simp_all only [EReal.add_bot, EReal.bot_add, EReal.bot_div_of_neg_ne_bot h (EReal.coe_ne_bot _),
      ← EReal.coe_div, EReal.top_add_top, EReal.top_add_coe, EReal.coe_add_top,
      ← EReal.coe_add, add_div, ne_eq, not_true_eq_false]

private theorem exponent_ne_bot (hw : volume (Metric.ball w r) ≠ ⊤) (K : E → ℝ) :
    volumeExponent K w r ≠ ⊥ := by
  apply ne_bot_of_le_ne_bot (EReal.coe_ne_bot (-1))
  apply le_volumeExponent_of_eventually_le
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually
    (eventually_ge_atTop (volume (Metric.ball w r)).toReal)] with ε h
  rw [Real.rpow_neg_one]
  exact (measure_mono Set.inter_subset_left).trans
    (by simpa [ENNReal.ofReal_toReal hw] using ENNReal.ofReal_le_ofReal h)

/-- On a product of balls, the volume exponent of a sum of nonnegative functions in separate
variables is at least the sum of their volume exponents. -/
theorem add_le_volumeExponent_add_separate
    (hp : ∀ x ∈ Metric.ball w r, 0 ≤ K x) (hq : ∀ y ∈ Metric.ball v r, 0 ≤ L y) :
    volumeExponent K w r + volumeExponent L v r ≤
      volumeExponent (fun p : E × F => K p.1 + L p.2) (w, v) r := by
  rw [volumeExponent_eq, volumeExponent_eq, volumeExponent_eq]
  refine EReal.le_liminf_add.trans (liminf_le_liminf ?_)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε he h1
  have hd := Real.log_neg he h1
  rw [Pi.add_apply]
  have hneg := EReal.top_div_of_neg_ne_bot (show (Real.log ε : EReal) < 0 by exact_mod_cast hd)
    (EReal.coe_ne_bot _)
  by_cases hk : sublevelVolume K w r ε = ⊤
  · rw [hk, ENNReal.log_top, hneg, EReal.bot_add]
    exact bot_le
  by_cases hl : sublevelVolume L v r ε = ⊤
  · rw [hl, ENNReal.log_top, hneg, EReal.add_bot]
    exact bot_le
  rw [← log_mul_div hk hl hd]
  apply EReal.div_le_div_right_of_nonpos (by exact_mod_cast hd.le)
  apply ENNReal.log_monotone
  rw [sublevelVolume, ← ball_prod_same, Measure.volume_eq_prod E F]
  by_cases hf : SFinite (volume : Measure F)
  · rw [sublevelVolume, sublevelVolume, ← Measure.prod_prod]
    apply measure_mono
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, h⟩
    exact ⟨⟨hx, (le_add_of_nonneg_right (hq _ hy)).trans h⟩,
      ⟨hy, (le_add_of_nonneg_left (hp _ hx)).trans h⟩⟩
  · rw [Measure.prod_eq_zero_of_not_sfinite hf, FunLike.coe_zero, Pi.zero_apply]
    exact zero_le

/-- Equality in `add_le_volumeExponent_add_separate` when the logarithmic volume ratio of the
first function converges. -/
theorem volumeExponent_add_separate [SFinite (volume : Measure F)]
    (hw : volume (Metric.ball w r) ≠ ⊤) (hv : volume (Metric.ball v r) ≠ ⊤)
    (hp : ∀ x ∈ Metric.ball w r, 0 ≤ K x) (hq : ∀ y ∈ Metric.ball v r, 0 ≤ L y)
    (ht : Tendsto (fun ε : ℝ => (sublevelVolume K w r ε).log / (Real.log ε : EReal))
      (𝓝[>] 0) (𝓝 (volumeExponent K w r))) :
    volumeExponent (fun p : E × F => K p.1 + L p.2) (w, v) r =
      volumeExponent K w r + volumeExponent L v r := by
  refine le_antisymm ?_ (add_le_volumeExponent_add_separate hp hq)
  let M := fun p : E × F => (K p.1 + L p.2) / 2
  have hle : volumeExponent (fun p : E × F => K p.1 + L p.2) (w, v) r ≤
      volumeExponent M (w, v) r := by
    apply volumeExponent_le_of_subset (show (0 : ℝ) < 2 by norm_num)
    refine Eventually.of_forall fun ε p h => ⟨h.1, ?_⟩
    have h' : (K p.1 + L p.2) / 2 ≤ ε := h.2
    change K p.1 + L p.2 ≤ 2 * ε
    linarith
  refine hle.trans ?_
  have hk := exponent_ne_bot hw K
  have hl := exponent_ne_bot hv L
  rw [volumeExponent_eq] at hl
  rw [volumeExponent_eq, ← ht.limsup_eq, volumeExponent_eq L]
  refine le_trans (liminf_le_liminf ?_) (EReal.liminf_add_le (.inl (ht.limsup_eq.symm ▸ hk))
    (.inr hl))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with ε he h1
  have hd := Real.log_neg he h1
  rw [Pi.add_apply, ← log_mul_div (sublevel_ne_top hw K ε) (sublevel_ne_top hv L ε) hd]
  apply EReal.div_le_div_right_of_nonpos (by exact_mod_cast hd.le)
  apply ENNReal.log_monotone
  rw [sublevelVolume, sublevelVolume, sublevelVolume, ← ball_prod_same,
    Measure.volume_eq_prod E F, ← Measure.prod_prod]
  apply measure_mono
  rintro ⟨x, y⟩ ⟨⟨hx, hk⟩, ⟨hy, hl⟩⟩
  exact ⟨⟨hx, hy⟩, (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((add_le_add (show K x ≤ ε from hk) (show L y ≤ ε from hl)).trans_eq (mul_two ε).symm)⟩

omit [MeasureSpace E] in
private theorem nonneg_small_balls (hp : ∀ᶠ x in 𝓝 w, 0 ≤ K x) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ Metric.ball w t, 0 ≤ K x := by
  obtain ⟨t, ht, h⟩ := Metric.eventually_nhds_iff_ball.1 hp
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds ht)] with u hu x hx
  exact h x (Metric.ball_subset_ball hu hx)

/-- The coefficient of a sum of functions in separate variables, each nonnegative near its point,
is at least the sum of the coefficients. -/
theorem add_le_learningCoeff_add_separate
    (hp : ∀ᶠ x in 𝓝 w, 0 ≤ K x) (hq : ∀ᶠ y in 𝓝 v, 0 ≤ L y) :
    learningCoeff K w + learningCoeff L v ≤
      learningCoeff (fun p : E × F => K p.1 + L p.2) (w, v) := by
  rw [← (tendsto_volumeExponent K w).liminf_eq, ← (tendsto_volumeExponent L v).liminf_eq,
    ← (tendsto_volumeExponent _ (w, v)).liminf_eq]
  refine EReal.le_liminf_add.trans (liminf_le_liminf ?_)
  filter_upwards [nonneg_small_balls hp, nonneg_small_balls hq] with t hk hl
  exact add_le_volumeExponent_add_separate hk hl

variable [IsLocallyFiniteMeasure (volume : Measure E)]
  [IsLocallyFiniteMeasure (volume : Measure F)]

/-- Equality in `add_le_learningCoeff_add_separate` when the logarithmic volume ratio of the first
function converges on arbitrarily small balls. -/
theorem learningCoeff_add_separate [SFinite (volume : Measure F)]
    (hp : ∀ᶠ x in 𝓝 w, 0 ≤ K x) (hq : ∀ᶠ y in 𝓝 v, 0 ≤ L y)
    (ht : ∃ᶠ δ in 𝓝[>] (0 : ℝ),
      Tendsto (fun ε : ℝ => (sublevelVolume K w δ ε).log / (Real.log ε : EReal))
        (𝓝[>] 0) (𝓝 (volumeExponent K w δ))) :
    learningCoeff (fun p : E × F => K p.1 + L p.2) (w, v) =
      learningCoeff K w + learningCoeff L v := by
  refine le_antisymm (learningCoeff_le_iff.mpr fun r hr => ?_)
    (add_le_learningCoeff_add_separate hp hq)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ r ∧
      volume (Metric.ball w t) ≠ ⊤ ∧ volume (Metric.ball v t) ≠ ⊤ ∧
      (∀ x ∈ Metric.ball w t, 0 ≤ K x) ∧ (∀ y ∈ Metric.ball v t, 0 ≤ L y) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds hr),
      finite_small_balls w, finite_small_balls v, nonneg_small_balls hp, nonneg_small_balls hq]
      with t ht0 htr hw hv hk hl using ⟨ht0, htr, hw, hv, hk, hl⟩
  obtain ⟨t, h, ht0, htr, hw, hv, hk, hl⟩ := (ht.and_eventually he).exists
  have heq := volumeExponent_add_separate hw hv hk hl h
  exact (volumeExponent_anti _ _ htr).trans (heq.le.trans
    (add_le_add (volumeExponent_le_learningCoeff K w ht0)
      (volumeExponent_le_learningCoeff L v ht0)))

end Cslib.MachineLearning
