/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Convex.Logconcave
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import CslibFrontier.Foundations.Analysis.Convex.SecantSlope
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Superlevel volume and measure concentration for log-concave functions

This module establishes the 1D sublevel tail bound and finite-dimensional superlevel volume and
measure concentration inequalities for log-concave functions from Lovász–Vempala
[LovaszVempala2007] (author-hosted March 2005 version, §5.2 Lemma 5.6(a) and §5.4 Lemmas 5.16 and
5.19).

## Main results

* `Cslib.ForMathlib.Convex.setIntegral_le_div_sSup_mul`: 1D sublevel tail bound
  `∫ x in {x | g x ≤ c}, g x ≤ (c / sSup (Set.range g)) * ∫ x, g x`
  ([LovaszVempala2007], Lemma 5.6(a), pp. 18–19).
* `Cslib.ForMathlib.Convex.measure_superlevel_le`: superlevel volume scaling
  `μ {x | s ≤ f x} ≤ ENNReal.ofReal ((log (M / s) / log (M / t)) ^ finrank ℝ E) * μ {x | t ≤ f x}`
  when `BddAbove (Set.range f)` ([LovaszVempala2007], Lemma 5.19, p. 30).
* `Cslib.ForMathlib.Convex.setIntegral_sublevel_exp_le`: high-dimensional sublevel measure bound
  `∫ x in {x | f x ≤ exp (-β * (n - 1)) * M}, f x ∂μ ≤ (exp (1 - β) * β) ^ (n - 1)` for `β ≥ 2`
  ([LovaszVempala2007], Lemma 5.16, pp. 27–28).

## References

* [LovaszVempala2007] L. Lovász and S. Vempala, *The Geometry of Logconcave Functions and Sampling
  Algorithms*, *Random Structures & Algorithms* 30(3), 307–358, 2007 (author-hosted March 2005
  version, §5.2 pp. 18–19 and §5.4 pp. 27–28, 30).
-/

public section

open MeasureTheory Real Set Filter Topology Cslib.ForMathlib.Analysis
open scoped ENNReal NNReal Pointwise

namespace Cslib.ForMathlib.Convex

section Sublevel1D

private theorem sSup_range_pos {E : Type*} [MeasurableSpace E] {μ : Measure E} {f : E → ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hbdd : BddAbove (Set.range f)) (hfpos : 0 < ∫ x, f x ∂μ) :
    0 < sSup (Set.range f) := by
  by_contra! hle
  linarith [integral_eq_zero_of_ae (ae_of_all μ fun x =>
    le_antisymm ((le_csSup hbdd (mem_range_self x)).trans hle) (hnn x))]

private theorem measure_eq_level_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] {c : ℝ} (hc : 0 < c) (hz : ∃ z : E, c < f z) :
    μ {x | f x = c} = 0 := by
  obtain ⟨z, hfz⟩ := hz
  have hsub : {x | f x = c} ⊆ frontier {y | c ≤ f y} := fun x hx => by
    refine ⟨subset_closure (le_of_eq hx.symm), fun hxint => ?_⟩
    have htend : Tendsto (fun ε : ℝ => x + ε • (x - z)) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds.add ((continuousAt_id : ContinuousAt id (0 : ℝ)).smul_const
        (x - z))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ε, hmem, hε⟩ :=
      ((htend.eventually (isOpen_interior.mem_nhds hxint)).and self_mem_nhdsWithin).exists
    let y := x + ε • (x - z)
    let t := ε / (1 + ε)
    have ht0 : 0 < t := div_pos hε (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hpt : (1 - t) • y + t • z = x := by
      have h1 : (1 - t) * ε = t := by simp only [t]; field_simp; ring
      simp only [y, smul_add, smul_smul, h1]; module
    have hmid := hf.rpow_mul_le y z t ⟨ht0.le, ht1.le⟩
    rw [hpt] at hmid
    have hgt : c < c ^ (1 - t) * f z ^ t := by
      calc c = c ^ (1 - t) * c ^ t := by rw [← rpow_add hc, sub_add_cancel, rpow_one]
        _ < c ^ (1 - t) * f z ^ t := mul_lt_mul_of_pos_left
            (rpow_lt_rpow hc.le hfz ht0) (rpow_pos_of_pos hc _)
    have hle : c ^ (1 - t) * f z ^ t ≤ f y ^ (1 - t) * f z ^ t :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow hc.le (interior_subset hmem) (sub_nonneg.2 ht1.le))
        (rpow_nonneg (hf.nonneg z) _)
    linarith [show f x = c from hx]
  exact measure_mono_null hsub ((hf.convex_superlevel c).addHaar_frontier μ)

private theorem superlevel_boundary_eq {g : ℝ → ℝ} (hg : IsLogconcave g) {c z x₀ : ℝ}
    (hc : 0 < c) (hgz : c < g z) (hbdd : BddAbove {x | c ≤ g x})
    (hx₀ : sSup {x | c ≤ g x} < x₀) (hgx₀ : 0 < g x₀) :
    let b := sSup {x | c ≤ g x}
    z < b ∧ g b = c := by
  intro b
  have hzb_lt : z < b := (le_csSup hbdd hgz.le).lt_of_ne fun hzb => by
    have hcont : ContinuousAt (fun t : ℝ => g z ^ (1 - t) * g x₀ ^ t) 0 :=
      ((continuousAt_const_rpow (hc.trans hgz).ne').comp
        (continuous_const.sub continuous_id).continuousAt).mul (continuousAt_const_rpow hgx₀.ne')
    obtain ⟨t, hgt, ht0, ht1⟩ :=
      ((hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
        (Ioi_mem_nhds (by simpa using hgz)) |>.and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hle := le_csSup hbdd (hgt.trans_le (hg.rpow_mul_le z x₀ t ⟨ht0.le, ht1.le⟩)).le
    simp only [smul_eq_mul] at hle
    nlinarith
  have hsupp_sub : Ioo z x₀ ⊆ Function.support g := Ioo_subset_Icc_self.trans
    ((isLogconcave_iff_convex_support_concaveOn_log.1 hg).2.1.ordConnected.out
      (hc.trans hgz).ne' hgx₀.ne')
  have hb_int : b ∈ interior (Function.support g) :=
    mem_interior.2 ⟨Ioo z x₀, hsupp_sub, isOpen_Ioo, ⟨hzb_lt, hx₀⟩⟩
  have hg_cont : ContinuousAt g b := by
    have hconc := (isLogconcave_iff_convex_support_concaveOn_log.1 hg).2.2
    have hcomp : ContinuousAt (fun x => exp (Real.log (g x))) b :=
      Real.continuous_exp.continuousAt.comp
        (hconc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hb_int))
    exact hcomp.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hzb_lt, hx₀⟩) fun x hx =>
      exp_log (lt_of_le_of_ne (hg.nonneg x) (Ne.symm (hsupp_sub hx))))
  refine ⟨hzb_lt, le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)⟩
  · obtain ⟨x, hgx, hbx⟩ :=
      ((hg_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi b))).eventually
        (Ioi_mem_nhds hlt) |>.and self_mem_nhdsWithin).exists
    exact absurd (le_csSup hbdd hgx.le) hbx.not_ge
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hg_cont.eventually (Iio_mem_nhds hlt))
    obtain ⟨x, hx, hbx⟩ := (lt_csSup_iff hbdd ⟨z, hgz.le⟩).1 (sub_lt_self b hδ)
    exact absurd hx (not_le_of_gt (hball (Metric.mem_ball.2
      (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [le_csSup hbdd hx]))))

private theorem right_tail_setIntegral_le {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    {c z : ℝ} (hc : 0 < c) (hgz : c < g z) (hbdd : BddAbove {x | c ≤ g x}) :
    let b := sSup {x | c ≤ g x}
    g z * ∫ x in Ioi b, g x ≤ c * ∫ x in Ioi z, g x := by
  intro b
  by_cases hall : ∀ x > b, g x ≤ 0
  · rw [setIntegral_eq_zero_of_forall_eq_zero
      fun x hx => le_antisymm (hall x hx) (hg.nonneg x), mul_zero]
    exact mul_nonneg hc.le (setIntegral_nonneg measurableSet_Ioi fun x _ => hg.nonneg x)
  obtain ⟨x₀, hx₀, hgx₀⟩ := by simpa only [not_forall, not_le] using hall
  obtain ⟨hzb_lt, hgb⟩ := superlevel_boundary_eq hg hc hgz hbdd hx₀ hgx₀
  have hgz_pos : 0 < g z := hc.trans hgz
  let γ : ℝ := Real.log (g z / c) / (b - z)
  have hγ : 0 < γ := div_pos (Real.log_pos ((one_lt_div hc).2 hgz)) (sub_pos.2 hzb_lt)
  let h : ℝ → ℝ := fun t => (g z * exp (γ * z)) * exp ((-γ) * t)
  have hh (t : ℝ) : h t = exp (Real.log (g z) - γ * (t - z)) := by
    rw [show Real.log (g z) - γ * (t - z) = Real.log (g z) + (γ * z + (-γ) * t) by ring,
      exp_add, exp_add, exp_log hgz_pos, ← mul_assoc]
  have hi_h (w : ℝ) : IntegrableOn h (Ioi w) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hγ) w).const_mul _
  have hi_exp (w : ℝ) : ∫ t in Ioi w, h t = h w / γ := (integral_const_mul _ _).trans <|
    (congrArg (_ * ·) (integral_exp_mul_Ioi (neg_lt_zero.2 hγ) w)).trans (by ring)
  have hexp_bz : h b = c := by
    rw [hh b, (div_mul_cancel₀ _ (sub_ne_zero.2 hzb_lt.ne') : γ * (b - z) = _),
      Real.log_div hgz_pos.ne' hc.ne', sub_sub_cancel, exp_log hc]
  have hi_exp_zb : ∫ t in Ioc z b, h t = (g z - c) / γ := by
    have hu := setIntegral_union (Ioc_disjoint_Ioi_same (a := z) (b := b)) measurableSet_Ioi
      ((hi_h z).mono_set Ioc_subset_Ioi_self) (hi_h b)
    rw [Ioc_union_Ioi_eq_Ioi hzb_lt.le, hi_exp z, hi_exp b, hexp_bz, hh z, sub_self, mul_zero,
      sub_zero, exp_log hgz_pos] at hu
    linarith [sub_div (g z) c γ]
  obtain ⟨_, hsupp, hconc⟩ := isLogconcave_iff_convex_support_concaveOn_log.1 hg
  have hzs : z ∈ Function.support g := hgz_pos.ne'
  have hbs : b ∈ Function.support g := show g b ≠ 0 from hgb ▸ hc.ne'
  have hslope : (Real.log (g b) - Real.log (g z)) / (b - z) = -γ := by
    rw [hgb, ← neg_div, ← neg_sub, Real.log_div hgz_pos.ne' hc.ne']
  have hA_le : ∫ t in Ioi b, g t ≤ c / γ := by
    rw [← hexp_bz, ← hi_exp b]
    refine setIntegral_mono_on hgi.integrableOn (hi_h b) measurableSet_Ioi fun t ht => ?_
    by_cases hgt : g t = 0
    · exact hgt.symm ▸ mul_nonneg (mul_nonneg hgz_pos.le (exp_pos _).le) (exp_pos _).le
    have hle := Cslib.le_secant_outside_of_slope_anti strictMonoOn_id
      (fun _ _ _ hu _ hw huv hvw => hconc.slope_anti_adjacent hu hw huv hvw)
      hzs hbs hgt hzb_lt (Or.inr ht.le)
    simp only [id_eq, hslope] at hle
    rw [← exp_log (lt_of_le_of_ne (hg.nonneg t) (Ne.symm hgt)), hh t]
    exact Real.exp_le_exp.2 (by linarith)
  have hB_ge : (g z - c) / γ ≤ ∫ t in Ioc z b, g t := by
    rw [← hi_exp_zb]
    refine setIntegral_mono_on ((hi_h z).mono_set Ioc_subset_Ioi_self)
      hgi.integrableOn measurableSet_Ioc fun t ht => ?_
    have hts : t ∈ Function.support g := hsupp.ordConnected.out hzs hbs ⟨ht.1.le, ht.2⟩
    have hsec := hconc.neg.secant_mono hzs hts hbs ht.1.ne' hzb_lt.ne' ht.2
    simp only [Pi.neg_apply, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub (Real.log (g b)),
      neg_div, hslope, neg_neg] at hsec
    rw [hh t, ← exp_log (lt_of_le_of_ne (hg.nonneg t) (Ne.symm hts))]
    exact Real.exp_le_exp.2 (by linarith [(div_le_iff₀ (sub_pos.2 ht.1)).1 hsec])
  rw [← Ioc_union_Ioi_eq_Ioi hzb_lt.le,
    setIntegral_union (Ioc_disjoint_Ioi_same (a := z) (b := b)) measurableSet_Ioi
      hgi.integrableOn hgi.integrableOn, mul_add]
  linarith [sub_mul (g z) c (∫ x in Ioi b, g x),
    (mul_le_mul_of_nonneg_left hA_le (sub_nonneg.2 hgz.le)).trans
      (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left hB_ge hc.le))]

private theorem setIntegral_sublevel_le_of_lt_sSup {g : ℝ → ℝ} (hg : IsLogconcave g)
    (hgi : Integrable g) {c M' : ℝ} (hc : 0 < c) (hcM' : c < M')
    (hM'M : M' < sSup (Set.range g)) (hbdd : BddAbove (Set.range g)) :
    M' * ∫ x in {x | g x ≤ c}, g x ≤ c * ∫ x, g x := by
  obtain ⟨_, ⟨z, rfl⟩, hgz⟩ := (lt_csSup_iff hbdd (range_nonempty g)).1 hM'M
  let L : Set ℝ := {x | c ≤ g x}
  have hL_bdd : BddAbove L ∧ BddBelow L := by
    obtain ⟨C, d, _, hd, hdec⟩ := hg.exists_exp_decay hgi
    let B : ℝ := Real.log (max C c / c) / d
    have habs : ∀ x ∈ L, |x| ≤ B := fun x hx => by
      have h1 : exp (d * |x|) ≤ max C c / c := (le_div_iff₀' hc).2 <|
        (le_div_iff₀ (exp_pos _)).1 <| by
          rw [div_eq_mul_inv, ← exp_neg, ← neg_mul]
          exact hx.trans ((hdec x).trans
            (mul_le_mul_of_nonneg_right (le_max_left C c) (exp_pos _).le))
      exact (le_div_iff₀' hd).2 <| by simpa using Real.log_le_log (exp_pos _) h1
    exact ⟨⟨B, fun x hx => (abs_le.1 (habs x hx)).2⟩, ⟨-B, fun x hx => (abs_le.1 (habs x hx)).1⟩⟩
  let a := sInf L
  let b := sSup L
  have hright := right_tail_setIntegral_le hg hgi hc (hcM'.trans hgz) hL_bdd.1
  have hneg_lc : IsLogconcave (fun x => g (-x)) :=
    hg.comp_affineMap (-(LinearMap.id (R := ℝ) (M := ℝ))).toAffineMap
  have hleft := right_tail_setIntegral_le hneg_lc hgi.comp_neg hc (z := -z)
    (by simpa using hcM'.trans hgz) ⟨-a, fun _ hx => le_neg.1 (csInf_le hL_bdd.2 hx)⟩
  have hint_neg (s : ℝ) : ∫ x in Ioi (-s), g (-x) = ∫ x in Iio s, g x := by
    simpa [show Neg.neg ⁻¹' Iio s = Ioi (-s) from by ext; simp] using
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding g (Iio s)
  dsimp only at hleft
  rw [show {x | c ≤ g (-x)} = -L from rfl, Real.sSup_neg, hint_neg a, hint_neg z, neg_neg] at hleft
  have hsub_ae : ({x | g x ≤ c} : Set ℝ) ≤ᵐ[volume] (Iio a ∪ Ioi b : Set ℝ) := by
    change ∀ᵐ x, x ∈ {x | g x ≤ c} → x ∈ Iio a ∪ Ioi b
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) (measure_union_null
      (measure_union_null (measure_singleton a) (measure_singleton b))
      (measure_eq_level_zero hg hc ⟨z, hcM'.trans hgz⟩))
    push Not at hx
    by_contra hnot
    simp only [mem_union, mem_Iio, mem_Ioi, mem_singleton_iff, not_or, not_lt] at hx hnot
    obtain ⟨u, hu, hux⟩ := (csInf_lt_iff hL_bdd.2 ⟨z, (hcM'.trans hgz).le⟩).1
      (lt_of_le_of_ne hx.2.1 (Ne.symm hnot.1.1))
    obtain ⟨v, hv, hxv⟩ := (lt_csSup_iff hL_bdd.1 ⟨z, (hcM'.trans hgz).le⟩).1
      (lt_of_le_of_ne hx.2.2 hnot.1.2)
    exact hnot.2 (le_antisymm hx.1
      ((hg.convex_superlevel c).ordConnected.out hu hv ⟨hux.le, hxv.le⟩))
  have hab : a ≤ b := (csInf_le hL_bdd.2 (show z ∈ L from (hcM'.trans hgz).le)).trans
    (le_csSup hL_bdd.1 (hcM'.trans hgz).le)
  have hint_sub : ∫ x in {x | g x ≤ c}, g x ≤ (∫ x in Iio a, g x) + ∫ x in Ioi b, g x :=
    (setIntegral_mono_set hgi.integrableOn (.of_forall hg.nonneg) hsub_ae).trans_eq
      (setIntegral_union
        (Set.disjoint_left.2 fun _ h1 h2 => by linarith [mem_Iio.1 h1, mem_Ioi.1 h2])
        measurableSet_Ioi hgi.integrableOn hgi.integrableOn)
  have hsplit_z : (∫ x in Iio z, g x) + (∫ x in Ioi z, g x) = ∫ x, g x := by
    have hcom := integral_add_compl (s := Iio z) measurableSet_Iio hgi
    rwa [compl_Iio, integral_Ici_eq_integral_Ioi] at hcom
  have hI_nn : 0 ≤ ∫ x in {x | g x ≤ c}, g x := integral_nonneg fun x => hg.nonneg x
  calc M' * ∫ x in {x | g x ≤ c}, g x
      ≤ g z * ∫ x in {x | g x ≤ c}, g x := mul_le_mul_of_nonneg_right hgz.le hI_nn
    _ ≤ g z * ((∫ x in Iio a, g x) + ∫ x in Ioi b, g x) :=
        mul_le_mul_of_nonneg_left hint_sub (hg.nonneg z)
    _ = g z * (∫ x in Iio a, g x) + g z * ∫ x in Ioi b, g x := mul_add _ _ _
    _ ≤ c * (∫ x in Iio z, g x) + c * ∫ x in Ioi z, g x := add_le_add hleft hright
    _ = c * ∫ x, g x := by rw [← mul_add, hsplit_z]

/-- For an integrable 1D log-concave function `g : ℝ → ℝ` and `c ≥ 0`,
`∫ x in {x | g x ≤ c}, g x ≤ (c / sSup (Set.range g)) * ∫ x, g x`
([LovaszVempala2007], Lemma 5.6(a), pp. 18–19). -/
theorem setIntegral_le_div_sSup_mul {g : ℝ → ℝ} (hg : IsLogconcave g) (hgi : Integrable g)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in {x | g x ≤ c}, g x ≤ c / sSup (Set.range g) * ∫ x, g x := by
  have hint_nn : 0 ≤ ∫ x, g x := integral_nonneg hg.nonneg
  rcases hint_nn.eq_or_lt with h0 | hpos
  · have hae : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hg.nonneg hgi).1 h0.symm
    rw [← h0, mul_zero, integral_eq_zero_of_ae (ae_restrict_of_ae hae)]
  have hbdd_range := hg.bddAbove_range hgi
  have hM_pos := sSup_range_pos hg.nonneg hbdd_range hpos
  let M := sSup (Set.range g)
  rcases hc.eq_or_lt with rfl | hc_pos
  · have h0 : ∫ x in {x | g x ≤ 0}, g x = 0 := setIntegral_eq_zero_of_forall_eq_zero
      fun x hx => le_antisymm hx (hg.nonneg x)
    rw [h0, zero_div, zero_mul]
  rcases le_or_gt M c with hMc | hcM
  · have hle : ∫ x in {x | g x ≤ c}, g x ≤ ∫ x, g x :=
      setIntegral_le_integral hgi (.of_forall hg.nonneg)
    exact hle.trans (le_mul_of_one_le_left hint_nn ((one_le_div hM_pos).2 hMc))
  rw [div_mul_eq_mul_div, le_div_iff₀' hM_pos]
  by_contra hlt
  push Not at hlt
  have hI_pos : 0 < ∫ x in {x | g x ≤ c}, g x := by
    have hnn : 0 ≤ ∫ x in {x | g x ≤ c}, g x := integral_nonneg fun x => hg.nonneg x
    by_contra hle
    push Not at hle
    have hI0 : ∫ x in {x | g x ≤ c}, g x = 0 := le_antisymm hle hnn
    rw [hI0, mul_zero] at hlt
    linarith [mul_nonneg hc_pos.le hint_nn]
  let I := ∫ x in {x | g x ≤ c}, g x
  let M' := max ((c + M) / 2) (((c * ∫ x, g x) / I + M) / 2)
  have hdiv_lt : (c * ∫ x, g x) / I < M := (div_lt_iff₀ hI_pos).2 hlt
  have hcM' : c < M' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM'M : M' < M := max_lt (by linarith) (by linarith)
  have hbound := setIntegral_sublevel_le_of_lt_sSup hg hgi hc_pos hcM' hM'M hbdd_range
  have hgt_div : (c * ∫ x, g x) / I < M' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hlt_bound : c * ∫ x, g x < M' * I := (div_lt_iff₀ hI_pos).1 hgt_div
  linarith

end Sublevel1D

section SuperlevelVolume

private theorem measure_superlevel_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] {s t M : ℝ} (hs : 0 < s) (hst : s < t) (htM : t < M)
    (hz : ∃ z : E, M ≤ f z) :
    μ {x | s ≤ f x} ≤
      ENNReal.ofReal ((Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E) *
        μ {x | t ≤ f x} := by
  obtain ⟨z, hzM⟩ := hz
  have ht_pos : 0 < t := hs.trans hst
  have hM_pos : 0 < M := ht_pos.trans htM
  have hlog_t : 0 < Real.log (M / t) := Real.log_pos ((one_lt_div ht_pos).2 htM)
  have hlog_s : 0 < Real.log (M / s) := Real.log_pos ((one_lt_div hs).2 (hst.trans htM))
  let u : ℝ := Real.log (M / t) / Real.log (M / s)
  let r : ℝ := Real.log (M / s) / Real.log (M / t)
  have hu_pos : 0 < u := div_pos hlog_t hlog_s
  have hu_le : u ≤ 1 := (div_le_one hlog_s).2 (Real.log_le_log (div_pos hM_pos ht_pos)
    (div_le_div_of_nonneg_left hM_pos.le hs hst.le))
  have hr_pos : 0 < r := div_pos hlog_s hlog_t
  have hru : r * u = 1 := by dsimp [r, u]; field_simp
  have hsub : {x | s ≤ f x} ⊆
      (fun y => z + y) '' (r • ((fun y => y - z) '' {x | t ≤ f x})) := by
    intro a ha
    let b := (1 - u) • z + u • a
    have hfb : t ≤ f b := by
      have hmid := hf.rpow_mul_le z a u ⟨hu_pos.le, hu_le⟩
      refine le_trans (le_of_eq ?_) ((mul_le_mul (rpow_le_rpow hM_pos.le hzM (sub_nonneg.2 hu_le))
        (rpow_le_rpow hs.le ha hu_pos.le) (rpow_nonneg hs.le _)
        (rpow_nonneg (hf.nonneg z) _)).trans hmid)
      rw [← exp_log ht_pos, rpow_def_of_pos hM_pos, rpow_def_of_pos hs, ← exp_add]
      congr 1
      have hdiv : u * (Real.log M - Real.log s) = Real.log M - Real.log t := by
        simp only [u, ← Real.log_div hM_pos.ne' hs.ne', ← Real.log_div hM_pos.ne' ht_pos.ne']
        exact div_mul_cancel₀ _ hlog_s.ne'
      rw [mul_sub, mul_one]
      linarith
    refine ⟨a - z, ⟨u • (a - z), ⟨b, hfb, by dsimp [b]; module⟩, ?_⟩, add_sub_cancel z a⟩
    dsimp only; rw [smul_smul, hru, one_smul]
  refine (measure_mono hsub).trans_eq ?_
  rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_smul,
    show (fun y => y - z) '' {x | t ≤ f x} = (fun w => w + z) ⁻¹' {x | t ≤ f x} from by
      ext w; simp [sub_eq_iff_eq_add],
    measure_preimage_add_right, abs_of_pos (pow_pos hr_pos _)]

/-- Level-set volume scaling for finite-dimensional log-concave functions
([LovaszVempala2007], Lemma 5.19, p. 30): for a log-concave function `f` with bounded range
(`BddAbove (Set.range f)`), `0 < s < t < M := sSup (Set.range f)`, and an additive Haar measure
`μ` on a finite-dimensional real normed space `E`,
`μ {x | s ≤ f x} ≤ ENNReal.ofReal ((log (M / s) / log (M / t)) ^ finrank ℝ E) * μ {x | t ≤ f x}`. -/
theorem measure_superlevel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hbdd : BddAbove (Set.range f)) {s t : ℝ}
    (hs : 0 < s) (hst : s < t) (htM : t < sSup (Set.range f)) :
    let M := sSup (Set.range f)
    μ {x | s ≤ f x} ≤
      ENNReal.ofReal ((Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E) *
        μ {x | t ≤ f x} := by
  intro M
  have ht_pos : 0 < t := hs.trans hst
  have hM_pos : 0 < M := ht_pos.trans htM
  have hlog_ne : Real.log (M / t) ≠ 0 := (Real.log_pos ((one_lt_div ht_pos).2 htM)).ne'
  rcases eq_or_ne (μ {x | t ≤ f x}) ⊤ with htop | hfin
  · have hpos : 0 < (Real.log (M / s) / Real.log (M / t)) ^ Module.finrank ℝ E := pow_pos
      (div_pos (Real.log_pos ((one_lt_div hs).2 (hst.trans htM)))
        (Real.log_pos ((one_lt_div ht_pos).2 htM))) _
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne']
    exact le_top
  let φ : ℝ → ℝ≥0∞ := fun m =>
    ENNReal.ofReal ((Real.log (m / s) / Real.log (m / t)) ^ Module.finrank ℝ E) * μ {x | t ≤ f x}
  have hcont : ContinuousAt
      (fun m : ℝ => (Real.log (m / s) / Real.log (m / t)) ^ Module.finrank ℝ E) M := by
    fun_prop (disch := first | exact hlog_ne | positivity)
  refine ge_of_tendsto (ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.continuousAt.comp
    hcont).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio M))) (Or.inr hfin)) ?_
  filter_upwards [Ioo_mem_nhdsLT htM] with m hm
  obtain ⟨_, ⟨z, rfl⟩, hzm⟩ := (lt_csSup_iff hbdd (range_nonempty f)).1 hm.2
  exact measure_superlevel_le_of_le hf hs hst hm.1 ⟨z, hzm.le⟩

private theorem measureReal_superlevel_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ} (hf : IsLogconcave f)
    {μ : Measure E} [μ.IsAddHaarMeasure] (hbdd : BddAbove (Set.range f)) (hfi : Integrable f μ)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htM : t < sSup (Set.range f)) :
    Real.log (sSup (Set.range f) / t) ^ Module.finrank ℝ E * μ.real {x | s ≤ f x} ≤
      Real.log (sSup (Set.range f) / s) ^ Module.finrank ℝ E * μ.real {x | t ≤ f x} := by
  have hfin : μ {x | t ≤ f x} ≠ ⊤ := (hfi.measure_ge_lt_top (hs.trans hst)).ne
  have hlt : 0 < Real.log (sSup (Set.range f) / t) :=
    Real.log_pos ((one_lt_div (hs.trans hst)).2 htM)
  have hnn : 0 ≤ (Real.log (sSup (Set.range f) / s) / Real.log (sSup (Set.range f) / t)) ^
      Module.finrank ℝ E :=
    pow_nonneg (div_pos (Real.log_pos ((one_lt_div hs).2 (hst.trans htM))) hlt).le _
  have hm := measure_superlevel_le hf (μ := μ) hbdd hs hst htM
  dsimp only at hm
  ennreal_to_real at hm
  rw [← measureReal_def, ← measureReal_def, div_pow, div_mul_eq_mul_div] at hm
  exact (le_div_iff₀' (pow_pos hlt _)).1 hm

private theorem integrableOn_Ioi_pow_mul_exp_neg {A : ℝ} (hA : 0 ≤ A) (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ k * exp (-y)) (Ioi A) := by
  refine ((integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (k : ℝ))
    (neg_one_lt_zero.trans_le k.cast_nonneg) one_pos).mono_set
    (Ioi_subset_Ioi hA)).congr_fun (fun y _ => ?_) measurableSet_Ioi
  simp [rpow_natCast, rpow_one]

private theorem integral_Ioi_pow_mul_exp_neg_succ (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∫ y in Ioi A, y ^ (m + 1) * exp (-y) =
      A ^ (m + 1) * exp (-A) + (m + 1 : ℝ) * ∫ y in Ioi A, y ^ m * exp (-y) := by
  have hd : ∀ y ∈ Ici A,
      HasDerivAt (fun t => -(t ^ (m + 1) * exp (-t)))
        (y ^ (m + 1) * exp (-y) - (m + 1 : ℝ) * (y ^ m * exp (-y))) y := fun y _ => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) ((m + 1 : ℝ) * y ^ m) y := by
      simpa using hasDerivAt_pow (m + 1) y
    have h2 : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-y)) y := by
      simpa using (hasDerivAt_id y).neg.exp
    exact ((h1.mul h2).neg).congr_deriv (by simp only [pow_succ]; ring)
  have him := (integrableOn_Ioi_pow_mul_exp_neg hA m).const_mul (m + 1 : ℝ)
  have him1 := integrableOn_Ioi_pow_mul_exp_neg hA (m + 1)
  have hsub : (fun y => y ^ (m + 1) * exp (-y) - (m + 1 : ℝ) * (y ^ m * exp (-y))) =
      (fun y => y ^ (m + 1) * exp (-y)) - (fun y => (m + 1 : ℝ) * (y ^ m * exp (-y))) := rfl
  have htend : Tendsto (fun t : ℝ => -(t ^ (m + 1) * exp (-t))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).neg
    rwa [neg_zero] at this
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hsub ▸ him1.sub him) htend
  rw [integral_sub him1 him, integral_const_mul, zero_sub, neg_neg] at hftc
  linarith

private theorem integral_Ioi_pow_mul_exp_neg (m : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∫ y in Ioi A, y ^ m * exp (-y) =
      (m.factorial : ℝ) * exp (-A) * ∑ k ∈ Finset.range (m + 1), A ^ k / (k.factorial : ℝ) := by
  induction m with
  | zero => simpa [Finset.range_one] using integral_exp_mul_Ioi (a := -1) (by norm_num) A
  | succ m ih =>
    rw [integral_Ioi_pow_mul_exp_neg_succ m hA, ih, Finset.sum_range_succ _ (m + 1),
      Nat.factorial_succ, mul_add]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private theorem integral_Ioi_pow_mul_exp_neg_zero (m : ℕ) :
    ∫ y in Ioi (0 : ℝ), y ^ m * exp (-y) = (m.factorial : ℝ) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 1) (q := (m : ℝ)) one_pos
    (neg_one_lt_zero.trans_le m.cast_nonneg)
  simp only [rpow_one, div_one, one_mul, Gamma_nat_eq_factorial] at h
  simpa only [rpow_natCast] using h

private theorem integral_Ioc_log_div_pow_Ioi (m : ℕ) {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) :
    IntegrableOn (fun s => (Real.log (M / s)) ^ (m + 1)) (Ioc 0 (M * exp (-a))) ∧
      ∫ s in Ioc 0 (M * exp (-a)), (Real.log (M / s)) ^ (m + 1) =
        M * (a ^ (m + 1) * exp (-a) + (m + 1 : ℝ) * ∫ y in Ioi a, y ^ m * exp (-y)) := by
  let φ : ℝ → ℝ := fun y => M * exp (-y)
  have hφ_deriv (y : ℝ) : HasDerivAt φ (-M * exp (-y)) y :=
    ((hasDerivAt_id y).neg.exp.const_mul M).congr_deriv (by simp)
  have hφ_inj : InjOn φ (Ioi a) := fun _ _ _ _ hxy =>
    neg_inj.1 (exp_injective (mul_left_cancel₀ hM.ne' hxy))
  have himg : φ '' Ioi a = Ioo 0 (M * exp (-a)) := by
    ext s
    refine ⟨?_, fun ⟨hs0, hsM⟩ => ⟨-Real.log (s / M), ?_, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mul_pos hM (exp_pos _), mul_lt_mul_of_pos_left (exp_lt_exp.2 (neg_lt_neg hy)) hM⟩
    · have hl := Real.log_lt_log (div_pos hs0 hM) ((div_lt_iff₀ hM).2 (by linarith))
      rw [Real.log_exp] at hl
      rw [mem_Ioi]; linarith
    · simp only [φ, neg_neg, exp_log (div_pos hs0 hM), mul_div_cancel₀ _ hM.ne']
  have hcov (y : ℝ) : |-M * exp (-y)| • (Real.log (M / φ y)) ^ (m + 1) =
      M * (y ^ (m + 1) * exp (-y)) := by
    have hlog : Real.log (M / φ y) = y := by
      simp [φ, div_mul_eq_div_div, div_self hM.ne', Real.log_inv]
    rw [abs_of_neg (by linarith [mul_pos hM (exp_pos (-y))]), smul_eq_mul, hlog]
    ring
  rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← himg,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun y _ => (hφ_deriv y).hasDerivWithinAt) hφ_inj,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun y _ => (hφ_deriv y).hasDerivWithinAt) hφ_inj]
  refine ⟨IntegrableOn.congr_fun ((integrableOn_Ioi_pow_mul_exp_neg ha (m + 1)).const_mul M)
      (fun y _ => (hcov y).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun y _ => hcov y, integral_const_mul,
    integral_Ioi_pow_mul_exp_neg_succ m ha]

private theorem exp_neg_sum_div_factorial_le (m : ℕ) {β : ℝ} (hβ : 2 ≤ β) :
    exp (-β * (m : ℝ)) * ∑ k ∈ Finset.range (m + 1), (β * (m : ℝ)) ^ k / (k.factorial : ℝ) ≤
      (exp (1 - β) * β) ^ m := by
  have h1 : ∑ k ∈ Finset.range (m + 1), (β * (m : ℝ)) ^ k / (k.factorial : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1), β ^ m * ((m : ℝ) ^ k / (k.factorial : ℝ)) :=
    Finset.sum_le_sum fun k hk => by
      rw [mul_pow, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
        (by positivity)
  have h2 := h1.trans_eq (Finset.mul_sum _ _ _).symm |>.trans
    (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg m.cast_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans_eq ?_
  rw [mul_pow, ← exp_natCast_mul, mul_comm (β ^ m), ← mul_assoc, ← exp_add]
  congr 2
  ring

/-- Sublevel tail bound for finite-dimensional log-concave probability densities
([LovaszVempala2007], Lemma 5.16, pp. 27–28): for any integrable log-concave probability density
`f` on a nontrivial finite-dimensional real normed space `E` with additive Haar measure `μ` and
`β ≥ 2`, `∫ x in {x | f x ≤ exp (-β * (n - 1)) * M}, f x ∂μ ≤ (exp (1 - β) * β) ^ (n - 1)`
where `n = Module.finrank ℝ E` and `M = sSup (Set.range f)`. -/
theorem setIntegral_sublevel_exp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {f : E → ℝ}
    (hf : IsLogconcave f) {μ : Measure E} [μ.IsAddHaarMeasure] (hfi : Integrable f μ)
    (hf1 : ∫ x, f x ∂μ = 1) {β : ℝ} (hβ : 2 ≤ β) :
    let n := Module.finrank ℝ E
    let M := sSup (Set.range f)
    ∫ x in {x | f x ≤ exp (-β * ((n : ℝ) - 1)) * M}, f x ∂μ ≤ (exp (1 - β) * β) ^ (n - 1) := by
  intro n M
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Module.finrank_pos (R := ℝ) (M := E))) with hn1 | hn2
  · simp only [n, ← hn1, Nat.cast_one, sub_self, mul_zero, exp_zero, one_mul]
    exact (setIntegral_le_integral hfi (.of_forall hf.nonneg)).trans_eq hf1
  let m : ℕ := n - 1
  have hnm : Module.finrank ℝ E = m + 1 := by omega
  have hbdd := hf.bddAbove_range_of_integral_pos hfi (by linarith)
  have hM_pos := sSup_range_pos hf.nonneg hbdd (by linarith)
  let A : ℝ := β * (m : ℝ)
  have hA_pos : 0 < A := mul_pos (by linarith) (Nat.cast_pos.2 (Nat.sub_pos_of_lt hn2))
  let c : ℝ := M * exp (-A)
  have hc_pos : 0 < c := by positivity
  have hcM : c < M := mul_lt_of_lt_one_right hM_pos (exp_lt_one_iff.2 (by linarith))
  rw [show (n : ℝ) - 1 = m by simp [m, Nat.cast_sub (by omega : 1 ≤ n)],
    show exp (-β * (m : ℝ)) * M = c by simp only [c, A, neg_mul, mul_comm]]
  let V : ℝ → ℝ := fun s => μ.real {x | s ≤ f x}
  let P : ℝ := ∫ x in {x | f x ≤ c}, f x ∂μ
  let Q : ℝ := c * V c + ∫ s in Ioc c M, V s
  have hmin_int : Integrable (fun x => min (f x) c) μ := hfi.mono'
    ((continuous_id.min continuous_const).comp_aestronglyMeasurable hfi.1) (.of_forall fun x => by
      simp [Real.norm_of_nonneg (le_min (hf.nonneg x) hc_pos.le)])
  have hPV : P + c * V c = ∫ s in Ioc 0 c, V s := by
    obtain ⟨_, ⟨z, rfl⟩, hfz⟩ := (lt_csSup_iff hbdd (range_nonempty f)).1 hcM
    have hV_c : μ.real {x | c < f x} = V c := congrArg ENNReal.toReal <| measure_congr <|
      ((ae_iff.2 (by simpa using measure_eq_level_zero hf hc_pos ⟨z, hfz⟩)).mono
        fun x (hx : f x ≠ c) => (⟨le_of_lt, fun h => lt_of_le_of_ne h hx.symm⟩ : c < f x ↔ c ≤ f x))
    have hS : NullMeasurableSet {x | f x ≤ c} μ := (hf.nullMeasurable μ) measurableSet_Iic
    have hmin_lc : ∫ x, min (f x) c ∂μ = ∫ s in Ioc 0 c, V s :=
      (hmin_int.integral_eq_integral_Ioc_meas_le
        (.of_forall fun x => le_min (hf.nonneg x) hc_pos.le)
        (.of_forall fun x => min_le_right _ _)).trans <| setIntegral_congr_fun measurableSet_Ioc
          fun s hs => congrArg (μ.real ·) (Set.ext fun x => by simp [show s ≤ c from hs.2])
    rw [← hmin_lc, ← integral_add_compl₀ hS hmin_int,
      setIntegral_congr_fun₀ hS fun x hx => min_eq_left hx,
      setIntegral_congr_fun₀ hS.compl fun x hx => min_eq_right (not_le.1 hx).le,
      show ({x | f x ≤ c} : Set E)ᶜ = {x | c < f x} from Set.ext fun _ => by simp,
      setIntegral_const, smul_eq_mul, hV_c, mul_comm]
  have hV_int_M : IntegrableOn V (Ioc 0 M) :=
    ⟨(Antitone.measurable fun _ _ hst =>
        measure_mono fun _ h => hst.trans h).ennreal_toReal.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ => measureReal_nonneg)).2 <|
        (setLIntegral_congr_fun measurableSet_Ioc fun s hs =>
          ENNReal.ofReal_toReal (hfi.measure_ge_lt_top hs.1).ne).trans_lt <|
        (lintegral_mono_set Ioc_subset_Ioi_self).trans_lt <| (lintegral_eq_lintegral_meas_le μ
          (.of_forall hf.nonneg) (hf.nullMeasurable μ).aemeasurable).symm ▸ hfi.lintegral_lt_top⟩
  have hPQ : P + Q = 1 := by
    have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hV_int_M.mono_set (Ioc_subset_Ioc_right hcM.le))
      (hV_int_M.mono_set (Ioc_subset_Ioc_left hc_pos.le))
    rw [Ioc_union_Ioc_eq_Ioc hc_pos.le hcM.le, ← hfi.integral_eq_integral_Ioc_meas_le
      (.of_forall hf.nonneg) (.of_forall fun x => le_csSup hbdd (mem_range_self x)), hf1] at hsplit
    linarith
  have hlogc : Real.log (M / c) = A := by
    simp [c, M, div_mul_eq_div_div, hM_pos.ne']
  let α : ℝ := V c / A ^ (m + 1)
  have hcV : c * V c = α * (M * A ^ (m + 1) * exp (-A)) := by
    dsimp only [α, c]
    field_simp
  let S : ℝ := exp (-A) * ∑ k ∈ Finset.range (m + 1), A ^ k / (k.factorial : ℝ)
  obtain ⟨hlog_low_int, hlog_low⟩ := integral_Ioc_log_div_pow_Ioi m hM_pos hA_pos.le
  obtain ⟨hlog_full_int, hlog_full⟩ := integral_Ioc_log_div_pow_Ioi m hM_pos le_rfl
  rw [integral_Ioi_pow_mul_exp_neg m hA_pos.le, mul_assoc] at hlog_low
  simp only [neg_zero, exp_zero, mul_one, zero_pow (Nat.succ_ne_zero m), zero_add,
    integral_Ioi_pow_mul_exp_neg_zero] at hlog_full_int hlog_full
  have hP_le : P ≤ α * M * (m + 1 : ℝ) * ((m.factorial : ℝ) * S) := by
    have hmono := setIntegral_mono_on
      (hV_int_M.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hcM.le)))
      ((hlog_low_int.mono_set Ioo_subset_Ioc_self).const_mul α) measurableSet_Ioo fun s hs => by
        have hm := measureReal_superlevel_le hf hbdd hfi hs.1 hs.2 hcM
        rw [hnm, hlogc] at hm
        exact ((le_div_iff₀' (pow_pos hA_pos _)).2 hm).trans_eq
          (by rw [mul_comm _ (V c), ← div_mul_eq_mul_div])
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      integral_const_mul, hlog_low] at hmono
    linarith [hPV, hcV, hmono]
  have hQ_ge : α * M * (m + 1 : ℝ) * ((m.factorial : ℝ) * (1 - S)) ≤ Q := by
    have hu := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hlog_low_int (hlog_full_int.mono_set (Ioc_subset_Ioc_left hc_pos.le))
    rw [Ioc_union_Ioc_eq_Ioc hc_pos.le hcM.le, hlog_full, hlog_low] at hu
    have hmono := setIntegral_mono_on
      ((hlog_full_int.mono_set (Ioo_subset_Ioc_self.trans
        (Ioc_subset_Ioc_left hc_pos.le))).const_mul α)
      (hV_int_M.mono_set (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_left hc_pos.le)))
      measurableSet_Ioo fun s hs => by
        have hm := measureReal_superlevel_le hf hbdd hfi hc_pos hs.1 hs.2
        rw [hnm, hlogc] at hm
        exact le_trans (le_of_eq (by rw [div_mul_eq_mul_div, mul_comm (V c)]))
          ((div_le_iff₀' (pow_pos hA_pos _)).2 hm)
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      integral_const_mul] at hmono
    have hu' := (congrArg (α * ·) hu).trans (mul_add α _ _)
    linarith [hcV, hmono, hu']
  have hS_le : S ≤ 1 := (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hA_pos.le (m + 1))
    (exp_pos (-A)).le).trans_eq (by rw [← exp_add, neg_add_cancel, exp_zero])
  have h12 := (mul_le_mul_of_nonneg_right hP_le (sub_nonneg.2 hS_le)).trans
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hQ_ge (by positivity : 0 ≤ S)))
  rw [show Q = 1 - P from eq_sub_of_add_eq' hPQ] at h12
  exact (by linarith : P ≤ S).trans
    (by simpa only [S, A, neg_mul] using exp_neg_sum_div_factorial_le m hβ)

end SuperlevelVolume

section Witnesses

private example {c : ℝ} (hc : 0 ≤ c) :
    let g := (Ici (0 : ℝ)).indicator (fun t => exp (-t))
    ∫ x in {x | g x ≤ c}, g x ≤ c / sSup (Set.range g) * ∫ x, g x := by
  intro g
  have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => -t) :=
    (-LinearMap.id (R := ℝ) (M := ℝ)).concaveOn (convex_Ici 0)
  have hg_lc : IsLogconcave g := by simpa [g] using isLogconcave_indicator_exp hconc
  have hgi : Integrable g := by
    rw [integrable_indicator_iff measurableSet_Ici, integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
    exact (integrableOn_Ioi_pow_mul_exp_neg le_rfl 0).congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  exact setIntegral_le_div_sSup_mul hg_lc hgi hc

private example (n : ℕ) [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : IsLogconcave f)
    (hfi : Integrable f volume) (hf1 : ∫ x, f x = 1) (hbdd : BddAbove (Set.range f))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htM : t < sSup (Set.range f))
    {β : ℝ} (hβ : 2 ≤ β) :
    let M := sSup (Set.range f)
    volume {x | s ≤ f x} ≤
        ENNReal.ofReal ((Real.log (M / s) / Real.log (M / t)) ^ n) * volume {x | t ≤ f x} ∧
      ∫ x in {x | f x ≤ exp (-β * ((n : ℝ) - 1)) * M}, f x ≤
        (exp (1 - β) * β) ^ (n - 1) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  refine ⟨?_, ?_⟩
  · simpa [hfin] using measure_superlevel_le hf (μ := volume) hbdd hs hst htM
  · simpa [hfin] using setIntegral_sublevel_exp_le hf hfi hf1 hβ

end Witnesses

end Cslib.ForMathlib.Convex
