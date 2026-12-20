/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MartonTransportation
import CslibFrontier.Probability.BinaryKL
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-dimensional Marton–Samson–Dembo conditional $T_2$ inequalities

Develops the scalar calculus inequalities, the 1D conditional squared disagreement functional
`oneDimT2`, Marton–Samson and Dembo's sharp support-floor bounds against `klSum`, the sharp
uniform-Boolean sandwich, and the exact diagonal characterization of TV-optimal couplings.
Re-exported by `CslibFrontier.Probability.MartonConditionalTransport`.

## Main definitions

* `Cslib.Probability.PMF.oneDimT2`: 1D conditional squared disagreement functional `τ_X(μ, ν)`.

## Main results

* `Cslib.Probability.PMF.dist_sq_le_oneDimT2`, `Cslib.Probability.PMF.dist_sq_le_oneDimT2_swap`:
  Cauchy–Schwarz lower bounds `dist μ ν ^ 2 ≤ oneDimT2 μ ν`.
* `Cslib.Probability.PMF.oneDimT2_add_swap_le_two_mul_klSum`: 1D Marton–Samson joint $T_2$ bound.
* `Cslib.Probability.PMF.oneDimT2_le_dembo_klSum`,
  `Cslib.Probability.PMF.oneDimT2_swap_le_dembo_klSum`: Dembo's sharp `2 * (1 - θ)` 1D bounds.
* `Cslib.Probability.PMF.oneDimT2_uniformBool_sandwich`: sharp factor-1 sandwich on `Bool`.
* `Cslib.Probability.PMF.optimal_coupling_diag_eq_min`,
  `Cslib.Probability.PMF.optimal_coupling_condDisagree_left`,
  `Cslib.Probability.PMF.optimal_coupling_condDisagreeSq_left`,
  `Cslib.Probability.PMF.optimal_coupling_condDisagreeSq_right`: exact diagonal characterization
  of TV-optimal couplings.

## References

* [S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*,
  2013][BoucheronLugosiMassart2013]
* [A. Dembo, *Information Inequalities and Concentration of Measure*, 1997][Dembo1997]
* [K. Marton, *Bounding $\bar{d}$-Distance by Informational Divergence: A Method to Prove Measure
  Concentration*, 1996][Marton1996]
-/

public section

namespace Cslib.Probability.PMF

open Finset Set InformationTheory Cslib.Probability
open scoped BigOperators ENNReal Cslib.Probability.PMF

/-! ### Scalar calculus lemmas -/

section ScalarInequalities

private theorem le_of_deriv_nonpos {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hnp : ∀ t ∈ Ioo a b, f' t ≤ 0) : f b ≤ f a :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hc
    (fun t ht => (hd t (by rwa [interior_Icc] at ht)).hasDerivWithinAt)
    (fun t ht => hnp t (by rwa [interior_Icc] at ht)) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

private theorem one_sub_sq_le_two_mul_klFun {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) ^ 2 ≤ 2 * klFun t := by
  let g : ℝ → ℝ := fun x => 2 * klFun x - (1 - x) ^ 2
  have hle := le_of_deriv_nonpos (f := g) (f' := fun x => 2 * (Real.log x - (x - 1))) ht1
    (by fun_prop)
    (fun x hx => (((hasDerivAt_klFun (ht0.trans_lt hx.1).ne').const_mul 2).sub
      (((hasDerivAt_id x).const_sub 1).pow 2)).congr_deriv (by simp only [id_eq]; ring))
    (fun x hx => by linarith [Real.log_le_sub_one_of_pos (ht0.trans_lt hx.1)])
  have hg1 : g 1 = 0 := by simp [g, klFun_one]
  linarith

private theorem sub_one_sq_div_le_two_mul_klFun {t : ℝ} (ht1 : 1 ≤ t) :
    (t - 1) ^ 2 / t ≤ 2 * klFun t := by
  let h : ℝ → ℝ := fun x => 2 * klFun x - x + 2 - x⁻¹
  have hle : h 1 ≤ h t := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 t)
    (f' := fun x => 2 * Real.log x - 1 + (x ^ 2)⁻¹)
    (by fun_prop (disch := intro x hx; linarith [hx.1]))
    (fun x hx => by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := zero_lt_one.trans hx.1
      exact ((((((hasDerivAt_klFun hx0.ne').const_mul 2).sub (hasDerivAt_id x)).add_const 2).sub
        (hasDerivAt_inv hx0.ne')).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      have hx0 : 0 < x := zero_lt_one.trans hx.1
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx0)
      rw [Real.log_inv] at hlog
      linarith [sq_nonneg (1 - x⁻¹),
        show (1 - x⁻¹) ^ 2 = 1 - 2 * x⁻¹ + (x ^ 2)⁻¹ by rw [← inv_pow]; ring])
    ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  have hh1 : h 1 = 0 := by norm_num [h, klFun_one]
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht1).ne'
  have hrew : (t - 1) ^ 2 / t = t - 2 + t⁻¹ := by field_simp [ht0]; ring
  linarith

private theorem dembo_binary_deriv_nonpos {t q : ℝ} (ht0 : 0 < t) (htq : t ≤ q)
    (hqhalf : q ≤ 1 / 2) :
    Real.log (t / q) - Real.log ((1 - t) / (1 - q)) + (q - t) / (q * (1 - q)) ≤ 0 := by
  have hq0 : 0 < q := ht0.trans_le htq
  have h1q : 0 < 1 - q := by linarith
  let G : ℝ → ℝ := fun y => Real.log y - Real.log (1 - y) - y / (q * (1 - q))
  have hc : ContinuousOn G (Icc t q) := by
    refine (ContinuousOn.sub ?_ ?_).sub (by fun_prop)
    · fun_prop (disch := intro y hy; linarith [hy.1])
    · fun_prop (disch := intro y hy; linarith [hy.2])
  have hmono : G t ≤ G q := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t q)
    (f' := fun y => 1 / y + 1 / (1 - y) - 1 / (q * (1 - q))) hc
    (fun y hy => by
      rw [interior_Icc] at hy
      have hy0 : 0 < y := ht0.trans hy.1
      have h1y : 0 < 1 - y := by linarith [hy.2]
      refine ((((Real.hasDerivAt_log hy0.ne').sub (((hasDerivAt_id y).const_sub 1).log h1y.ne')).sub
        ((hasDerivAt_id y).div_const (q * (1 - q)))).congr_deriv ?_).hasDerivWithinAt
      simp only [id_eq, one_div]
      ring)
    (fun y hy => by
      rw [interior_Icc] at hy
      have hy0 : 0 < y := ht0.trans hy.1
      have h1y : 0 < 1 - y := by linarith [hy.2]
      have hsum : 1 / y + 1 / (1 - y) = 1 / (y * (1 - y)) := by field_simp; ring
      have hprod : y * (1 - y) ≤ q * (1 - q) := by
        have : q * (1 - q) - y * (1 - y) = (q - y) * (1 - q - y) := by ring
        linarith [mul_nonneg (show 0 ≤ q - y by linarith [hy.2])
          (show 0 ≤ 1 - q - y by linarith [hy.2])]
      linarith [one_div_le_one_div_of_le (mul_pos hy0 h1y) hprod])
    ⟨le_rfl, htq⟩ ⟨htq, le_rfl⟩ htq
  rw [Real.log_div ht0.ne' hq0.ne', Real.log_div (by linarith) h1q.ne',
    show (q - t) / (q * (1 - q)) = q / (q * (1 - q)) - t / (q * (1 - q)) by ring]
  linarith

/-- Dembo's binary KL quadratic lower bound [Dembo1997]: for `0 ≤ p ≤ q ≤ 1 / 2` with `q > 0`,
`(q - p) ^ 2 / (2 * q * (1 - q)) ≤ binaryKL p q`. -/
private theorem dembo_binary_le_binaryKL {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) :
    (q - p) ^ 2 / (2 * q * (1 - q)) ≤ binaryKL p q := by
  have hq1 : q < 1 := by linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let F : ℝ → ℝ := fun t => binaryKL t q - (q - t) ^ 2 / (2 * q * (1 - q))
  have hle := le_of_deriv_nonpos (f := F)
    (f' := fun t => Real.log (t / q) - Real.log ((1 - t) / (1 - q)) + (q - t) / (q * (1 - q)))
    hpq (by fun_prop)
    (fun t ht => by
      have hkl := hasDerivAt_binaryKL_left (hp0.trans_lt ht.1) (ht.2.trans hq1) hq0 hq1
      have hquad := (((hasDerivAt_id t).const_sub q).pow 2).div_const (2 * q * (1 - q))
      refine (hkl.sub hquad).congr_deriv ?_
      simp only [id_eq]
      field_simp [hq0.ne', h1q.ne']
      ring)
    (fun t ht => dembo_binary_deriv_nonpos (hp0.trans_lt ht.1) ht.2.le hqhalf)
  have hFq : F q = 0 := by simp [F]
  linarith

private noncomputable def klExcess (x t : ℝ) : ℝ :=
  x * klFun ((x + t) / x)

private theorem klExcess_zero (x : ℝ) : klExcess x 0 = 0 := by
  by_cases hx : x = 0 <;> simp [klExcess, hx, klFun_one]

private theorem klFun_one_add_mul_le {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hu : 0 ≤ u) :
    klFun (1 + r * u) ≤ r * klFun (1 + u) := by
  have h := InformationTheory.convexOn_klFun.2 (x := 1) (y := 1 + u) (Set.mem_Ici.mpr zero_le_one)
    (Set.mem_Ici.mpr (by linarith)) (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)
  simpa [klFun_one, show 1 - r + r * (1 + u) = 1 + r * u by ring] using h

private theorem klExcess_antitone_left {x y t : ℝ} (hx : 0 < x) (hxy : x ≤ y) (ht : 0 ≤ t) :
    klExcess y t ≤ klExcess x t := by
  have hy : 0 < y := hx.trans_le hxy
  have h := klFun_one_add_mul_le (r := x / y) (u := t / x) (by positivity)
    ((div_le_one hy).mpr hxy) (by positivity)
  rw [show 1 + x / y * (t / x) = (y + t) / y by field_simp [hx.ne', hy.ne'],
    show 1 + t / x = (x + t) / x by field_simp [hx.ne']] at h
  simpa only [klExcess, ← mul_assoc, mul_div_cancel₀ _ hy.ne'] using
    mul_le_mul_of_nonneg_left h hy.le

private theorem klExcess_sum_le {ι : Type*} (s : Finset ι) {x : ℝ} (hx : 0 < x)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, klExcess x (f i) ≤ klExcess x (∑ i ∈ s, f i) := by
  set S := ∑ i ∈ s, f i
  have hSnn : 0 ≤ S := Finset.sum_nonneg hf
  rcases hSnn.eq_or_lt with hS0 | hSpos
  · have hzero := (Finset.sum_eq_zero_iff_of_nonneg hf).mp hS0.symm
    rw [Finset.sum_eq_zero fun i hi => by rw [hzero i hi, klExcess_zero], ← hS0, klExcess_zero]
  · calc ∑ i ∈ s, klExcess x (f i)
        ≤ ∑ i ∈ s, (f i / S) * klExcess x S := Finset.sum_le_sum fun i hi => by
          have h := klFun_one_add_mul_le (r := f i / S) (u := S / x)
            (div_nonneg (hf i hi) hSpos.le) ((div_le_one hSpos).mpr (Finset.single_le_sum hf hi))
            (by positivity)
          rw [show 1 + f i / S * (S / x) = (x + f i) / x by field_simp [hx.ne', hSpos.ne'],
            show 1 + S / x = (x + S) / x by field_simp [hx.ne']] at h
          rw [klExcess, klExcess, mul_left_comm]
          exact mul_le_mul_of_nonneg_left h hx.le
      _ = klExcess x S := by rw [← Finset.sum_mul, ← Finset.sum_div, div_self hSpos.ne', one_mul]

/-- Finite log-sum / perspective Jensen inequality for `klFun`: for nonnegative `a, b` on `s`
with `b i = 0 → a i = 0` and `0 < ∑ i ∈ s, b i`,
`(∑ i ∈ s, b i) * klFun ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤ ∑ i ∈ s, b i * klFun (a i / b i)`. -/
private theorem sum_mul_klFun_div_ge {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (habs : ∀ i ∈ s, b i = 0 → a i = 0) (hB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, b i) * klFun ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, b i * klFun (a i / b i) := by
  set B := ∑ i ∈ s, b i
  have h := InformationTheory.convexOn_klFun.map_sum_le (t := s) (w := fun i => b i / B)
    (p := fun i => a i / b i) (fun i hi => div_nonneg (hb i hi) hB.le)
    (by rw [← Finset.sum_div, div_self hB.ne']) (fun i hi => div_nonneg (ha i hi) (hb i hi))
  have hnum : ∑ i ∈ s, (b i / B) • (a i / b i) = (∑ i ∈ s, a i) / B := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases (hb i hi).eq_or_lt with hb0 | hbpos
    · simp [← hb0, habs i hi hb0.symm]
    · simp only [smul_eq_mul]
      field_simp [hbpos.ne', hB.ne']
  rw [hnum] at h
  have hmul := mul_le_mul_of_nonneg_left h hB.le
  simpa only [smul_eq_mul, Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ hB.ne'] using hmul

end ScalarInequalities

/-! ### 1D conditional $T_2$ bounds and TV-optimal coupling diagonal identities -/

section OneDimT2

variable {α : Type*} [Fintype α]

/-- 1D conditional squared disagreement functional
`τ_X(μ, ν) = ∑ a, μ(a) * max(0, 1 - ν(a) / μ(a))²`. Under any TV-optimal coupling of `(μ, ν)`,
this equals `E_{X ~ μ}[Pr[X ≠ Y | X]²]`. Swapping the arguments gives `τ_Y(μ, ν) = oneDimT2 ν μ`. -/
@[expose] noncomputable def oneDimT2 (μ ν : PMF α) : ℝ :=
  ∑ a, (μ a).toReal * max 0 (1 - (ν a).toReal / (μ a).toReal) ^ 2

theorem oneDimT2_nonneg (μ ν : PMF α) : 0 ≤ oneDimT2 μ ν :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

@[simp] theorem oneDimT2_self (μ : PMF α) : oneDimT2 μ μ = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : (μ a).toReal = 0 <;> simp [ha]

omit [Fintype α] in
private theorem mem_support_of_toReal_lt {μ ν : PMF α} {a : α}
    (h : (μ a).toReal < (ν a).toReal) : a ∈ ν.support :=
  (PMF.mem_support_iff ν a).mpr fun hz => by
    simp only [hz, ENNReal.toReal_zero] at h
    linarith [ENNReal.toReal_nonneg (a := μ a)]

omit [Fintype α] in
private theorem sum_toReal_le_one_sub [Finite α] {ν : PMF α} {s : Finset α} {b : α} (hb : b ∉ s) :
    ∑ a ∈ s, (ν a).toReal ≤ 1 - (ν b).toReal := by
  classical
  let _ := Fintype.ofFinite α
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => (ν a).toReal)
    (Finset.subset_erase.mpr ⟨Finset.subset_univ s, hb⟩) (fun _ _ _ => ENNReal.toReal_nonneg)
  rwa [Finset.sum_erase_eq_sub (Finset.mem_univ b), sum_toReal] at h

private theorem oneDimT2_term_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * max 0 (1 - y / x) ^ 2 = if y < x then (x - y) ^ 2 / x else 0 := by
  split_ifs with h
  · have hxpos : 0 < x := by linarith
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one hxpos).mpr h.le))]
    field_simp [hxpos.ne']
  · rcases hx.eq_or_lt with rfl | hxpos
    · simp
    · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hxpos).mpr (not_lt.mp h)))]
      ring

private theorem oneDimT2_eq_sum_filter (μ ν : PMF α) :
    oneDimT2 μ ν =
      ∑ a ∈ Finset.univ.filter (fun a => (ν a).toReal < (μ a).toReal),
        ((μ a).toReal - (ν a).toReal) ^ 2 / (μ a).toReal := by
  classical
  unfold oneDimT2
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun _ _ =>
    oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem klSum_eq_sum_mul_klFun {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    klSum μ ν = ∑ a, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
  unfold klSum
  have hterm (a : α) : (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) =
      (μ a).toReal * Real.log ((μ a).toReal / (ν a).toReal) + (ν a).toReal - (μ a).toReal := by
    by_cases hν : ν a = 0
    · simp [hν, apply_eq_zero_of_support_subset hsupp hν]
    · have hνpos : 0 < (ν a).toReal := ENNReal.toReal_pos hν (PMF.apply_ne_top _ _)
      rw [klFun_apply]
      field_simp [hνpos.ne']
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_toReal, add_sub_cancel_right]

private theorem exists_gt_of_exists_lt_pmf {μ ν : PMF α}
    (hne : (Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)).Nonempty) :
    (Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)).Nonempty := by
  classical
  by_contra h
  have hall : ∀ a, (μ a).toReal ≤ (ν a).toReal := fun a =>
    not_lt.mp fun hlt => h ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩⟩
  obtain ⟨b, hb⟩ := hne
  have hsum_lt := Finset.sum_lt_sum (fun a _ => hall a)
    ⟨b, Finset.mem_univ b, (Finset.mem_filter.mp hb).2⟩
  rw [sum_toReal, sum_toReal] at hsum_lt
  exact lt_irrefl 1 hsum_lt

private theorem dist_sq_le_filter_mass_mul_oneDimT2 (μ ν : PMF α) :
    dist μ ν ^ 2 ≤
      (∑ a ∈ Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal), (μ a).toReal) *
        oneDimT2 μ ν := by
  classical
  let s := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun a => Real.sqrt (μ a).toReal)
    (fun a => ((μ a).toReal - (ν a).toReal) / Real.sqrt (μ a).toReal)
  rw [Finset.sum_congr rfl fun a ha => mul_div_cancel₀ _
        (Real.sqrt_pos.mpr (ENNReal.toReal_nonneg.trans_lt (Finset.mem_filter.mp ha).2)).ne',
      ← dist_eq_sum_filter_lt μ ν] at hcs
  rw [oneDimT2_eq_sum_filter]
  simpa only [div_pow, Real.sq_sqrt ENNReal.toReal_nonneg] using hcs

/-- Cauchy–Schwarz lower bound: `dist μ ν ^ 2 ≤ oneDimT2 μ ν` for finite distributions `μ, ν`. -/
theorem dist_sq_le_oneDimT2 (μ ν : PMF α) : dist μ ν ^ 2 ≤ oneDimT2 μ ν := by
  classical
  have hmass :
      ∑ a ∈ Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal), (μ a).toReal ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (f := fun a => (μ a).toReal)
      fun _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal μ)
  exact (dist_sq_le_filter_mass_mul_oneDimT2 μ ν).trans
    (mul_le_of_le_one_left (oneDimT2_nonneg μ ν) hmass)

/-- Symmetric Cauchy–Schwarz lower bound: `dist μ ν ^ 2 ≤ oneDimT2 ν μ`. -/
theorem dist_sq_le_oneDimT2_swap (μ ν : PMF α) : dist μ ν ^ 2 ≤ oneDimT2 ν μ := by
  rw [dist_comm]
  exact dist_sq_le_oneDimT2 ν μ

/-- **1D Marton–Samson joint conditional $T_2$ inequality** [Marton1996,
BoucheronLugosiMassart2013]: `oneDimT2 μ ν + oneDimT2 ν μ ≤ 2 * klSum μ ν` whenever
`μ.support ⊆ ν.support`. -/
theorem oneDimT2_add_swap_le_two_mul_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    oneDimT2 μ ν + oneDimT2 ν μ ≤ 2 * klSum μ ν := by
  rw [klSum_eq_sum_mul_klFun hsupp, Finset.mul_sum]
  unfold oneDimT2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  by_cases hν : ν a = 0
  · simp [hν, apply_eq_zero_of_support_subset hsupp hν]
  have hνpos : 0 < (ν a).toReal := ENNReal.toReal_pos hν (PMF.apply_ne_top _ _)
  set t := (μ a).toReal / (ν a).toReal
  rcases lt_trichotomy (ν a).toReal (μ a).toReal with hlt | heq | hgt
  · rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr hlt.le), add_zero,
      show ((μ a).toReal - (ν a).toReal) ^ 2 / (μ a).toReal = (ν a).toReal * ((t - 1) ^ 2 / t) by
        simp only [t]; field_simp [hνpos.ne', (hνpos.trans hlt).ne'],
      mul_left_comm]
    gcongr
    exact sub_one_sq_div_le_two_mul_klFun ((one_le_div hνpos).mpr hlt.le)
  · simp [t, heq, div_self (heq ▸ hνpos.ne'), klFun_one]
  · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_left hgt, zero_add,
      show ((ν a).toReal - (μ a).toReal) ^ 2 / (ν a).toReal = (ν a).toReal * (1 - t) ^ 2 by
        simp only [t]; field_simp [hνpos.ne'],
      mul_left_comm]
    gcongr
    exact one_sub_sq_le_two_mul_klFun (by positivity) ((div_le_one hνpos).mpr hgt.le)

private theorem dist_sq_le_one_sub_mul_oneDimT2_swap {μ ν : PMF α} {θ : ℝ}
    {a₀ : α} (ha₀_lt : (ν a₀).toReal < (μ a₀).toReal) (hθa₀ : θ ≤ (ν a₀).toReal) :
    dist μ ν ^ 2 ≤ (1 - θ) * oneDimT2 ν μ := by
  classical
  have hnotmem : a₀ ∉ Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal) := fun h => by
    linarith [(Finset.mem_filter.mp h).2]
  have hqNeg : ∑ a ∈ Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal), (ν a).toReal ≤
      1 - θ := by linarith [sum_toReal_le_one_sub (ν := ν) hnotmem]
  rw [dist_comm]
  exact (dist_sq_le_filter_mass_mul_oneDimT2 ν μ).trans
    (mul_le_mul_of_nonneg_right hqNeg (oneDimT2_nonneg ν μ))

private theorem dembo_empty_filter_le {μ ν ρ σ : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal)
    (hne : ¬(Finset.univ.filter (fun a : α => (σ a).toReal < (ρ a).toReal)).Nonempty) :
    oneDimT2 ρ σ ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  rw [oneDimT2_eq_sum_filter, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
  obtain ⟨a₀, ha₀⟩ := ν.support_nonempty
  have hθ_le_1 : 0 ≤ 1 - θ := sub_nonneg.mpr ((hθ a₀ ha₀).trans (toReal_apply_le_one ν a₀))
  have hkl : 0 ≤ klSum μ ν := klSum_nonneg hsupp
  positivity

/-- **Dembo's sharp `2 * (1 - θ)` 1D conditional $T_2$ inequality ($X$-side)** [Dembo1997]:
if `θ` lower-bounds `(ν a).toReal` on `ν.support`, then
`oneDimT2 μ ν ≤ 2 * (1 - θ) * klSum μ ν`. -/
theorem oneDimT2_le_dembo_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal) :
    oneDimT2 μ ν ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  set sPos := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  by_cases hne : sPos.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have ha₀_lt : (ν a₀).toReal < (μ a₀).toReal := (Finset.mem_filter.mp ha₀).2
    have ha₀_supp : a₀ ∈ ν.support := hsupp (mem_support_of_toReal_lt ha₀_lt)
    have hθX : θ * oneDimT2 μ ν ≤ dist μ ν ^ 2 := by
      rw [oneDimT2_eq_sum_filter, Finset.mul_sum, dist_eq_sum_filter_lt]
      refine (Finset.sum_le_sum fun a ha => ?_).trans (Finset.sum_sq_le_sq_sum_of_nonneg fun a ha =>
        sub_nonneg.mpr (Finset.mem_filter.mp ha).2.le)
      have hlt : (ν a).toReal < (μ a).toReal := (Finset.mem_filter.mp ha).2
      have hμpos : 0 < (μ a).toReal := ENNReal.toReal_nonneg.trans_lt hlt
      have hθ_le_μ : θ ≤ (μ a).toReal := (hθ a (hsupp (mem_support_of_toReal_lt hlt))).trans hlt.le
      rw [mul_div_assoc', div_le_iff₀ hμpos, mul_comm _ (μ a).toReal]
      gcongr
    have hθ_le_1 : θ ≤ 1 := (hθ a₀ ha₀_supp).trans (toReal_apply_le_one ν a₀)
    have hdistY := dist_sq_le_one_sub_mul_oneDimT2_swap ha₀_lt (hθ a₀ ha₀_supp)
    have hjoint := oneDimT2_add_swap_le_two_mul_klSum hsupp
    have hmul : (1 - θ) * (oneDimT2 μ ν + oneDimT2 ν μ) ≤ (1 - θ) * (2 * klSum μ ν) := by gcongr
    linarith
  · exact dembo_empty_filter_le hsupp hθ hne

private theorem sum_binaryKL_filter_lt_le_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support) :
    ∑ b ∈ Finset.univ.filter (fun a => (μ a).toReal < (ν a).toReal),
        binaryKL (μ b).toReal (ν b).toReal ≤ klSum μ ν := by
  classical
  set sPos := Finset.univ.filter (fun a : α => (ν a).toReal < (μ a).toReal)
  set sNeg := Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)
  by_cases hne : sNeg.Nonempty
  · obtain ⟨a₀, ha₀⟩ := exists_gt_of_exists_lt_pmf hne
    set x := ∑ a ∈ sPos, (ν a).toReal
    have hxpos : 0 < x :=
      (ENNReal.toReal_pos (hsupp (mem_support_of_toReal_lt (Finset.mem_filter.mp ha₀).2))
        (PMF.apply_ne_top _ _)).trans_le
        (Finset.single_le_sum (fun _ _ => ENNReal.toReal_nonneg) ha₀)
    have hstep1 : ∑ b ∈ sNeg, binaryKL (μ b).toReal (ν b).toReal ≤
        ∑ b ∈ sNeg, (ν b).toReal * klFun ((μ b).toReal / (ν b).toReal) +
          ∑ b ∈ sNeg, klExcess x ((ν b).toReal - (μ b).toReal) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [binaryKL_def]
      have hxle : x ≤ 1 - (ν b).toReal := sum_toReal_le_one_sub fun h => by
        linarith [(Finset.mem_filter.mp h).2, (Finset.mem_filter.mp hb).2]
      rw [show (1 - (ν b).toReal) * klFun ((1 - (μ b).toReal) / (1 - (ν b).toReal)) =
          klExcess (1 - (ν b).toReal) ((ν b).toReal - (μ b).toReal) by
            unfold klExcess; congr 2; ring]
      gcongr
      exact klExcess_antitone_left hxpos hxle (sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le)
    have hstep2 : ∑ b ∈ sNeg, klExcess x ((ν b).toReal - (μ b).toReal) ≤
        ∑ a ∈ sPos, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
      calc _ ≤ klExcess x (∑ b ∈ sNeg, ((ν b).toReal - (μ b).toReal)) :=
            klExcess_sum_le sNeg hxpos fun b hb => sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le
        _ = x * klFun ((∑ a ∈ sPos, (μ a).toReal) / x) := by
            rw [← dist_eq_sum_filter_lt ν μ, dist_comm, dist_eq_sum_filter_lt μ ν,
              Finset.sum_sub_distrib]
            unfold klExcess
            congr 2
            ring
        _ ≤ _ := sum_mul_klFun_div_ge sPos (fun _ _ => ENNReal.toReal_nonneg)
            (fun _ _ => ENNReal.toReal_nonneg) (fun a _ hν0 => by
              have hνz : ν a = 0 :=
                ((ENNReal.toReal_eq_zero_iff _).mp hν0).resolve_right (PMF.apply_ne_top _ _)
              simp [apply_eq_zero_of_support_subset hsupp hνz]) hxpos
    have hdisj : Disjoint sNeg sPos := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    calc _ ≤ ∑ a ∈ sNeg ∪ sPos, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) := by
          rw [Finset.sum_union hdisj]; linarith
      _ ≤ ∑ a, (ν a).toReal * klFun ((μ a).toReal / (ν a).toReal) :=
          Finset.sum_le_univ_sum_of_nonneg fun a => mul_nonneg ENNReal.toReal_nonneg
            (klFun_nonneg (by positivity))
      _ = klSum μ ν := (klSum_eq_sum_mul_klFun hsupp).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact klSum_nonneg hsupp

private theorem dembo_binary_term_le {p q θ : ℝ} (hp0 : 0 ≤ p) (hpq : p < q) (hq1 : q < 1)
    (hθ_le_q : θ ≤ q) (hθ_half : θ ≤ 1 / 2) :
    (q - p) ^ 2 / q ≤ 2 * (1 - θ) * binaryKL p q := by
  have hq0 : 0 < q := lt_of_le_of_lt hp0 hpq
  have hp1 : p ≤ 1 := hpq.le.trans hq1.le
  have hkl_nn : 0 ≤ binaryKL p q := binaryKL_nonneg ⟨hp0, hp1⟩ ⟨hq0.le, hq1.le⟩
  rcases le_total q (1 / 2) with hle_half | hge_half
  · have hdembo := dembo_binary_le_binaryKL hp0 hpq.le hq0 hle_half
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    calc (q - p) ^ 2 / q = 2 * (1 - q) * ((q - p) ^ 2 / (2 * q * (1 - q))) := by
          field_simp [hq0.ne', h1q.ne']
      _ ≤ 2 * (1 - q) * binaryKL p q := by gcongr
      _ ≤ 2 * (1 - θ) * binaryKL p q := by gcongr
  · calc (q - p) ^ 2 / q ≤ (q - p) ^ 2 / (1 / 2) := by gcongr
      _ = 2 * (p - q) ^ 2 := by ring
      _ ≤ binaryKL p q := two_mul_sq_le_binaryKL ⟨hp0, hp1⟩ hq0 hq1
      _ ≤ 2 * (1 - θ) * binaryKL p q := le_mul_of_one_le_left hkl_nn (by linarith)

/-- **Dembo's sharp `2 * (1 - θ)` 1D conditional $T_2$ inequality ($Y$-side)** [Dembo1997]:
if `θ` lower-bounds `(ν a).toReal` on `ν.support`, then
`oneDimT2 ν μ ≤ 2 * (1 - θ) * klSum μ ν`. -/
theorem oneDimT2_swap_le_dembo_klSum {μ ν : PMF α} (hsupp : μ.support ⊆ ν.support)
    {θ : ℝ} (hθ : ∀ a ∈ ν.support, θ ≤ (ν a).toReal) :
    oneDimT2 ν μ ≤ 2 * (1 - θ) * klSum μ ν := by
  classical
  set sNeg := Finset.univ.filter (fun a : α => (μ a).toReal < (ν a).toReal)
  by_cases hne : sNeg.Nonempty
  · obtain ⟨a₀, ha₀⟩ := exists_gt_of_exists_lt_pmf hne
    have ha₀_supp : a₀ ∈ ν.support := hsupp (mem_support_of_toReal_lt (Finset.mem_filter.mp ha₀).2)
    have ha₀_pos : 0 < (ν a₀).toReal := ENNReal.toReal_pos ha₀_supp (PMF.apply_ne_top _ _)
    have hpair_le : ∀ b ∈ sNeg, (ν b).toReal ≤ 1 - (ν a₀).toReal := fun b hb => by
      simpa using sum_toReal_le_one_sub (ν := ν) (s := {b}) (b := a₀) fun h => by
        rw [Finset.mem_singleton.mp h] at ha₀
        linarith [(Finset.mem_filter.mp ha₀).2, (Finset.mem_filter.mp hb).2]
    have hθ_half : θ ≤ 1 / 2 := by
      obtain ⟨b₀, hb₀⟩ := hne
      linarith [hθ a₀ ha₀_supp, hθ b₀ (mem_support_of_toReal_lt (Finset.mem_filter.mp hb₀).2),
        hpair_le b₀ hb₀]
    calc oneDimT2 ν μ
        = ∑ b ∈ sNeg, ((ν b).toReal - (μ b).toReal) ^ 2 / (ν b).toReal :=
          oneDimT2_eq_sum_filter ν μ
      _ ≤ ∑ b ∈ sNeg, 2 * (1 - θ) * binaryKL (μ b).toReal (ν b).toReal :=
          Finset.sum_le_sum fun b hb =>
            have hlt := (Finset.mem_filter.mp hb).2
            dembo_binary_term_le ENNReal.toReal_nonneg hlt (by linarith [hpair_le b hb])
              (hθ b (mem_support_of_toReal_lt hlt)) hθ_half
      _ = 2 * (1 - θ) * ∑ b ∈ sNeg, binaryKL (μ b).toReal (ν b).toReal := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (1 - θ) * klSum μ ν := by
          gcongr
          · linarith
          · exact sum_binaryKL_filter_lt_le_klSum hsupp
  · exact dembo_empty_filter_le hsupp hθ hne

/-- **Sharp uniform-Boolean 1D sandwich**: for `μ : PMF Bool` and `U = PMF.uniformOfFintype Bool`,
`dist μ U ^ 2 ≤ oneDimT2 μ U ≤ 2 * dist μ U ^ 2 = oneDimT2 U μ ≤ klSum μ U`. -/
theorem oneDimT2_uniformBool_sandwich (μ : PMF Bool) :
    dist μ (PMF.uniformOfFintype Bool) ^ 2 ≤ oneDimT2 μ (PMF.uniformOfFintype Bool) ∧
      oneDimT2 μ (PMF.uniformOfFintype Bool) ≤ 2 * dist μ (PMF.uniformOfFintype Bool) ^ 2 ∧
      2 * dist μ (PMF.uniformOfFintype Bool) ^ 2 = oneDimT2 (PMF.uniformOfFintype Bool) μ ∧
      oneDimT2 (PMF.uniformOfFintype Bool) μ ≤ klSum μ (PMF.uniformOfFintype Bool) := by
  let U := PMF.uniformOfFintype Bool
  have hU (b : Bool) : (U b).toReal = 1 / 2 := by simp [U, PMF.uniformOfFintype_apply]
  have hfalse : (μ false).toReal = 1 - (μ true).toReal := by
    have h := sum_toReal μ
    rw [Fintype.sum_bool] at h
    linarith
  have hdist : dist μ U = |(μ true).toReal - 1 / 2| := dist_uniformOfFintype_bool μ
  have hsupp : μ.support ⊆ U.support := fun _ _ => by simp [U, PMF.mem_support_iff]
  have hT2Y : 2 * dist μ U ^ 2 = oneDimT2 U μ := by
    rw [oneDimT2, Fintype.sum_bool, oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      hU true, hU false, hfalse, hdist, sq_abs]
    split_ifs
    · linarith
    · ring
    · ring
    · have : (μ true).toReal = 1 / 2 := by linarith
      rw [this]
      norm_num
  have hT2X_le : oneDimT2 μ U ≤ 2 * dist μ U ^ 2 := by
    rw [oneDimT2, Fintype.sum_bool, oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      oneDimT2_term_eq ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      hU true, hU false, hfalse, hdist, sq_abs]
    split_ifs
    · linarith
    · calc ((μ true).toReal - 1 / 2) ^ 2 / (μ true).toReal + 0
          ≤ ((μ true).toReal - 1 / 2) ^ 2 / (1 / 2) + 0 := by gcongr
        _ = 2 * ((μ true).toReal - 1 / 2) ^ 2 := by ring
    · calc 0 + (1 - (μ true).toReal - 1 / 2) ^ 2 / (1 - (μ true).toReal)
          ≤ 0 + (1 - (μ true).toReal - 1 / 2) ^ 2 / (1 / 2) := by gcongr
        _ = 2 * ((μ true).toReal - 1 / 2) ^ 2 := by ring
    · rw [add_zero]
      positivity
  refine ⟨dist_sq_le_oneDimT2 μ U, hT2X_le, hT2Y, ?_⟩
  rw [← hT2Y]
  exact two_mul_dist_sq_le_klSum hsupp

/-- Every TV-optimal coupling `ω` of `(μ, ν)` places exact mass `min (μ a) (ν a)` on every
diagonal pair `(a, a)`. -/
theorem optimal_coupling_diag_eq_min {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) (a : α) :
    ω (a, a) = min (μ a) (ν a) := by
  classical
  have hle : ∀ x : α, (ω (x, x)).toReal ≤ min (μ x).toReal (ν x).toReal := fun x =>
    le_min (by ennreal_to_real using hω.1 ▸ apply_le_map_fst ω x x)
      (by ennreal_to_real using hω.2 ▸ le_map_apply ω Prod.snd (x, x))
  have hdiag_sum : ∑ x : α, (ω (x, x)).toReal = 1 - dist μ ν := by
    have h := toOuterMeasure_toReal_compl ω {ab : α × α | ab.1 = ab.2}
    rw [show ({ab : α × α | ab.1 = ab.2}ᶜ : Set (α × α)) = {ab | ab.1 ≠ ab.2} from rfl, hdis,
      toOuterMeasure_apply_toReal, Fintype.sum_prod_type] at h
    simp only [Set.mem_ofPred_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    linarith
  have hsum_eq : ∑ x : α, (ω (x, x)).toReal = ∑ x : α, min (μ x).toReal (ν x).toReal := by
    rw [hdiag_sum, sum_min_toReal]
  have hreal : (ω (a, a)).toReal = min (μ a).toReal (ν a).toReal :=
    (Finset.sum_eq_sum_iff_of_le fun x _ => hle x).mp hsum_eq a (Finset.mem_univ a)
  have hmin_ne : min (μ a) (ν a) ≠ ⊤ := ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (min_le_left _ _)
  ennreal_to_real
  exact hreal.trans (ENNReal.toReal_min (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).symm

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `X`-conditioned disagreement probability
equals `max 0 (1 - ν(a) / μ(a))` for every `a ∈ μ.support`. -/
theorem optimal_coupling_condDisagree_left {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν)
    {a : α} (ha : a ∈ μ.support) :
    ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal =
      max 0 (1 - (ν a).toReal / (μ a).toReal) := by
  classical
  have hcomp : ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal =
      1 - ((conditionalSnd ω a) a).toReal := by
    rw [show ({b | a ≠ b} : Set α) = {a}ᶜ from Set.ext fun _ => ne_comm,
      toOuterMeasure_toReal_compl, PMF.toOuterMeasure_apply_singleton]
  rw [hcomp, conditionalSnd_apply ω a (hω.1.symm ▸ ha), hω.1,
    optimal_coupling_diag_eq_min hω hdis a, ENNReal.toReal_div,
    ENNReal.toReal_min (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have hμpos : 0 < (μ a).toReal := ENNReal.toReal_pos ha (PMF.apply_ne_top _ _)
  rcases le_total (μ a).toReal (ν a).toReal with h | h
  · rw [min_eq_left h, div_self hμpos.ne', sub_self,
      max_eq_left (sub_nonpos.mpr ((one_le_div hμpos).mpr h))]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr ((div_le_one hμpos).mpr h))]

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `X`-conditioned squared disagreement
expectation equals `oneDimT2 μ ν`. -/
theorem optimal_coupling_condDisagreeSq_left {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) :
    ∑ a, (μ a).toReal * ((conditionalSnd ω a).toOuterMeasure {b | a ≠ b}).toReal ^ 2 =
      oneDimT2 μ ν := by
  unfold oneDimT2
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ μ.support
  · rw [optimal_coupling_condDisagree_left hω hdis ha]
  · rw [PMF.mem_support_iff, Classical.not_not] at ha
    simp [ha]

/-- Under any TV-optimal coupling `ω` of `(μ, ν)`, the `Y`-conditioned squared disagreement
expectation equals `oneDimT2 ν μ`. -/
theorem optimal_coupling_condDisagreeSq_right {μ ν : PMF α} {ω : PMF (α × α)}
    (hω : IsCoupling ω μ ν)
    (hdis : (ω.toOuterMeasure {ab | ab.1 ≠ ab.2}).toReal = dist μ ν) :
    ∑ b, (ν b).toReal *
        ((conditionalSnd (ω.map Prod.swap) b).toOuterMeasure {a | a ≠ b}).toReal ^ 2 =
      oneDimT2 ν μ := by
  have hdis_swap : ((ω.map Prod.swap).toOuterMeasure {ba | ba.1 ≠ ba.2}).toReal = dist ν μ := by
    rw [PMF.toOuterMeasure_map_apply, dist_comm, ← hdis]
    congr 2
    exact Set.ext fun ⟨_, _⟩ => ne_comm
  simpa only [show ∀ b : α, ({a : α | a ≠ b} : Set α) = {a | b ≠ a} from
    fun _ => Set.ext fun _ => ne_comm] using
    optimal_coupling_condDisagreeSq_left hω.symm hdis_swap

end OneDimT2

end Cslib.Probability.PMF
