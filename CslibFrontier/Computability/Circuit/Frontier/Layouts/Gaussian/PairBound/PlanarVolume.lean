/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Planar quadrilateral and reflected-cone volume bounds

Lebesgue area upper bounds for the planar cross-straddling region
`planarRectSet b1 b2 rb vx vy ξ η` arising after orthogonal conditioning of a matched pair of
degree-`3` stars on their sum projections:

* `volume_planarRectSet_le_out`: global piecewise-trapezoid and reflected-cone upper bound valid
  for all `(ξ, η) ∈ ℝ × ℝ` under `0 < rb`, `0 ≤ vx, vy`, `x1, x2 < 1`,
  `vx * vy ≤ 2 * rb ^ 2`, and `detM = (1 - x1) * (1 - x2) - P > 0`.
* `volume_planarRectSet_le_in`: global upper bound (`≤`) combining quadratic `O(|b1| * |b2|)`
  interior-cone residuals on `k2 * |ξ| ≤ |η| ∧ k1 * |η| ≤ |ξ|` with `volume_planarRectSet_le_out`
  tail bounds on `{|η| < k2 * |ξ|}` and `{|ξ| < k1 * |η|}`, requiring the same hypotheses with
  `detM2 = (1 - x1) * (1 - x2) - 2 * P > 0`.
-/

public section

open MeasureTheory Real Set
open scoped ENNReal NNReal Interval

namespace Cslib.Circuits.Frontier.Gaussian.PairBound

/-- Planar cross-straddling fiber `{ (x, y) | |x| < |ξ - b1*rb*x + b1*vx*y| ∧
|y| < |η + b2*vy*x - b2*rb*y| }`. -/
@[expose] def planarRectSet (b1 b2 rb vx vy ξ η : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1| < |ξ - b1 * rb * p.1 + b1 * vx * p.2| ∧
       |p.2| < |η + b2 * vy * p.1 - b2 * rb * p.2|}

theorem measurableSet_planarRectSet_quad (b1 b2 rb vx vy : ℝ) :
    MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) |
      let (p, r) := q
      p ∈ planarRectSet b1 b2 rb vx vy r.1 r.2} :=
  (measurableSet_lt (by fun_prop : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => |q.1.1|)
    (by fun_prop)).inter
    (measurableSet_lt (by fun_prop : Measurable fun q : (ℝ × ℝ) × (ℝ × ℝ) => |q.1.2|)
      (by fun_prop))

theorem measurableSet_planarRectSet (b1 b2 rb vx vy ξ η : ℝ) :
    MeasurableSet (planarRectSet b1 b2 rb vx vy ξ η) :=
  (measurableSet_planarRectSet_quad b1 b2 rb vx vy).preimage
    (measurable_id.prodMk (measurable_const (a := (ξ, η))))

private theorem volume_between_linear_le {U₀ U₁ α₀ β₀ α₁ β₁ : ℝ} (hU : U₀ ≤ U₁)
    (hlin : ∀ u, U₀ ≤ u → u < U₁ → α₀ + β₀ * u ≤ α₁ + β₁ * u) :
    volume {p : ℝ × ℝ | U₀ ≤ p.1 ∧ p.1 < U₁ ∧
        α₀ + β₀ * p.1 ≤ p.2 ∧ p.2 < α₁ + β₁ * p.1} ≤
      ENNReal.ofReal ((α₁ - α₀) * (U₁ - U₀) + (β₁ - β₀) / 2 * (U₁ ^ 2 - U₀ ^ 2)) := by
  let S : Set (ℝ × ℝ) := {p | U₀ ≤ p.1 ∧ p.1 < U₁ ∧ α₀ + β₀ * p.1 ≤ p.2 ∧ p.2 < α₁ + β₁ * p.1}
  have hSm : MeasurableSet S := (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_le (by fun_prop) measurable_snd).inter
        (measurableSet_lt measurable_snd (by fun_prop))))
  let g : ℝ → ℝ := (Ico U₀ U₁).indicator fun u => (α₁ - α₀) + (β₁ - β₀) * u
  have hcont : Continuous fun u : ℝ => (α₁ - α₀) + (β₁ - β₀) * u := by fun_prop
  rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
  refine (lintegral_mono (g := fun u => ENNReal.ofReal (g u)) fun u => ?_).trans ?_
  · dsimp only [g]
    by_cases hu : u ∈ Ico U₀ U₁
    · rw [show Prod.mk u ⁻¹' S = Ico (α₀ + β₀ * u) (α₁ + β₁ * u) from Set.ext fun _ => by
        simp [S, hu.1, hu.2], Real.volume_Ico, indicator_of_mem hu]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [show Prod.mk u ⁻¹' S = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ h =>
        hu ⟨h.1, h.2.1⟩, measure_empty, indicator_of_notMem hu, ENNReal.ofReal_zero]
  · rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff measurableSet_Ico).mpr
          (hcont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self))
        (ae_of_all _ fun u => Set.indicator_nonneg (fun u hu => by linarith [hlin u hu.1 hu.2]) u),
      integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hU, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y => (α₁ - α₀) * y + (β₁ - β₀) / 2 * y ^ 2)
        (fun x _ => (((hasDerivAt_id x).const_mul (α₁ - α₀)).add
          ((hasDerivAt_pow 2 x).const_mul ((β₁ - β₀) / 2))).congr_deriv (by ring))
        (hcont.intervalIntegrable U₀ U₁)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private theorem volume_preimage_swap (S : Set (ℝ × ℝ)) :
    volume (Prod.swap ⁻¹' S) = volume S := by
  rw [Measure.volume_eq_prod, Measure.measurePreserving_swap.measure_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding, ← Measure.volume_eq_prod]

private theorem volume_between_linear_swap_le {V₀ V₁ α₀ β₀ α₁ β₁ : ℝ} (hV : V₀ ≤ V₁)
    (hlin : ∀ v, V₀ ≤ v → v < V₁ → α₀ + β₀ * v ≤ α₁ + β₁ * v) :
    volume {p : ℝ × ℝ | V₀ ≤ p.2 ∧ p.2 < V₁ ∧
        α₀ + β₀ * p.2 ≤ p.1 ∧ p.1 < α₁ + β₁ * p.2} ≤
      ENNReal.ofReal ((α₁ - α₀) * (V₁ - V₀) + (β₁ - β₀) / 2 * (V₁ ^ 2 - V₀ ^ 2)) :=
  (volume_preimage_swap {q : ℝ × ℝ | V₀ ≤ q.1 ∧ q.1 < V₁ ∧
    α₀ + β₀ * q.1 ≤ q.2 ∧ q.2 < α₁ + β₁ * q.1}).symm ▸ volume_between_linear_le hV hlin

private theorem volume_origin_triangle_le {m00 m01 A u_star v_star : ℝ}
    (hm00 : 0 < m00) (hA_nn : 0 ≤ A) (hv_nn : 0 ≤ v_star) (huv : 0 < v_star ∨ 0 < u_star)
    (hA : m00 * u_star + m01 * v_star = A) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        u_star * p.2 ≤ v_star * p.1 ∧ m00 * p.1 + m01 * p.2 < A} ≤
      ENNReal.ofReal (A * v_star / (2 * m00)) := by
  rcases eq_or_lt_of_le hv_nn with rfl | hv_pos
  · refine (measure_mono (t := univ ×ˢ ({0} : Set ℝ)) ?_).trans ?_
    · exact fun p ⟨_, hp2, hdiag, _⟩ => ⟨trivial, le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith only [hdiag])
          (huv.resolve_left (lt_irrefl 0))) hp2⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
      exact bot_le
  rcases eq_or_lt_of_le hA_nn with rfl | hA_pos
  · refine (measure_mono (t := (∅ : Set (ℝ × ℝ))) ?_).trans (by simp)
    exact fun p ⟨_, hp2, hdiag, hlt⟩ => by
      nlinarith only [mul_le_mul_of_nonneg_left hdiag hm00.le,
        mul_neg_of_pos_of_neg hv_pos hlt, hA, hp2]
  · refine (measure_mono ?_).trans ((volume_between_linear_swap_le (V₀ := 0) (V₁ := v_star)
      (α₀ := 0) (β₀ := u_star / v_star) (α₁ := A / m00) (β₁ := -m01 / m00) hv_pos.le fun v _ hv1 =>
      by
        rw [← sub_nonneg, show A / m00 + -m01 / m00 * v - (0 + u_star / v_star * v) =
            A * (v_star - v) / (m00 * v_star) by
          rw [← hA]
          field_simp [hm00.ne', hv_pos.ne']
          ring]
        exact div_nonneg (mul_nonneg hA_pos.le (sub_nonneg.mpr hv1.le)) (by positivity)).trans_eq
      (congrArg ENNReal.ofReal (by
        rw [← hA]
        field_simp [hm00.ne', hv_pos.ne']
        ring)))
    rintro p ⟨_, hp2, hdiag, hlt⟩
    have hvp : A * p.2 < A * v_star := by
      rw [← hA] at hlt ⊢
      linarith only [mul_le_mul_of_nonneg_left hdiag hm00.le, mul_lt_mul_of_pos_left hlt hv_pos]
    exact ⟨hp2, lt_of_mul_lt_mul_left hvp hA_pos.le, by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hv_pos]
        linarith only [hdiag],
      by
        rw [show A / m00 + -m01 / m00 * p.2 = (A - m01 * p.2) / m00 by ring, lt_div_iff₀ hm00]
        linarith only [hlt]⟩

private theorem volume_quad_shoelace_le {m00 m01 m10 m11 A B : ℝ}
    (hm00 : 0 < m00) (hm11 : 0 < m11) (hdM : 0 < m00 * m11 - m01 * m10)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu_nn : 0 ≤ (m11 * A - m01 * B) / (m00 * m11 - m01 * m10))
    (hv_nn : 0 ≤ (m00 * B - m10 * A) / (m00 * m11 - m01 * m10)) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B} ≤
      ENNReal.ofReal (A * B / (m00 * m11 - m01 * m10) -
        m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
        m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))) := by
  set dM := m00 * m11 - m01 * m10
  set u_s := (m11 * A - m01 * B) / dM
  set v_s := (m00 * B - m10 * A) / dM
  have ⟨hcram1, hcram2⟩ : m00 * u_s + m01 * v_s = A ∧ m11 * v_s + m10 * u_s = B := by
    refine ⟨?_, ?_⟩ <;> dsimp only [u_s, v_s] <;> field_simp [hdM.ne'] <;> dsimp only [dM] <;> ring
  by_cases h0 : u_s = 0 ∧ v_s = 0
  · have hA0 : A = 0 := by simpa [h0.1, h0.2] using hcram1.symm
    have hB0 : B = 0 := by simpa [h0.1, h0.2] using hcram2.symm
    refine (measure_mono (t := (∅ : Set (ℝ × ℝ))) ?_).trans (by simp)
    rintro p ⟨hp1, hp2, h1, h2⟩
    rw [hA0] at h1
    rw [hB0] at h2
    rcases le_or_gt 0 m01 with hm01 | hm01
    · nlinarith only [hm00, hp1, hp2, hm01, h1]
    · nlinarith only [hdM, hp1,
        (show (m00 * m11 - m01 * m10) * p.1 < 0 by nlinarith only [hm11, hm01, h1, h2])]
  · have huv : 0 < v_s ∨ 0 < u_s :=
      hv_nn.eq_or_lt.symm.imp id fun hv0 => lt_of_le_of_ne hu_nn fun hu0 => h0 ⟨hu0.symm, hv0.symm⟩
    rw [← show A * v_s / (2 * m00) + B * u_s / (2 * m11) =
        A * B / dM - m10 * A ^ 2 / (2 * m00 * dM) - m01 * B ^ 2 / (2 * m11 * dM) by
      dsimp only [u_s, v_s]
      field_simp [hm00.ne', hm11.ne', hdM.ne']
      ring, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (measure_mono (t :=
        {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ u_s * p.2 ≤ v_s * p.1 ∧ m00 * p.1 + m01 * p.2 < A} ∪
        Prod.swap ⁻¹' {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ v_s * q.2 ≤ u_s * q.1 ∧
          m11 * q.1 + m10 * q.2 < B}) ?_).trans ((measure_union_le _ _).trans (add_le_add
        (volume_origin_triangle_le hm00 hA hv_nn huv hcram1) ((volume_preimage_swap _).trans_le
          (volume_origin_triangle_le hm11 hB hu_nn huv.symm hcram2))))
    exact fun p ⟨hp1, hp2, h1, h2⟩ => (le_total (u_s * p.2) (v_s * p.1)).imp
      (fun h => ⟨hp1, hp2, h, h1⟩) fun h =>
      ⟨hp2, hp1, h, (by linarith only [h2] : m11 * p.2 + m10 * p.1 < B)⟩

private def quadrantRectSet (m00 m00p m01 m10 m11 m11p A B : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    (m00 * p.1 + m01 * p.2 < A ∨ m00p * p.1 - m01 * p.2 < -A) ∧
    (m10 * p.1 + m11 * p.2 < B ∨ -m10 * p.1 + m11p * p.2 < -B)}

private theorem measurableSet_quadrantRectSet (m00 m00p m01 m10 m11 m11p A B : ℝ) :
    MeasurableSet (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_le measurable_const measurable_snd).inter
      (((measurableSet_lt (f := fun p : ℝ × ℝ => m00 * p.1 + m01 * p.2) (by fun_prop)
          measurable_const).union
        (measurableSet_lt (f := fun p : ℝ × ℝ => m00p * p.1 - m01 * p.2) (by fun_prop)
          measurable_const)).inter
      ((measurableSet_lt (f := fun p : ℝ × ℝ => m10 * p.1 + m11 * p.2) (by fun_prop)
          measurable_const).union
        (measurableSet_lt (f := fun p : ℝ × ℝ => -m10 * p.1 + m11p * p.2) (by fun_prop)
          measurable_const))))

private noncomputable def quadMMTerm (m00 m01 m10 m11 A B : ℝ) : ℝ :=
  if 0 ≤ m01 ∧ 0 ≤ m10 then A * B / (m00 * m11)
  else if 0 ≤ m01 ∧ m10 < 0 then
    A * B / (m00 * m11) + (-m10) * A ^ 2 / (2 * m11 * m00 ^ 2)
  else if m01 < 0 ∧ 0 ≤ m10 then
    A * B / (m00 * m11) + (-m01) * B ^ 2 / (2 * m00 * m11 ^ 2)
  else
    A * B / (m00 * m11 - m01 * m10) +
      (-m10) * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) +
      (-m01) * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))

private noncomputable def mixedOutTerm (a b c d A : ℝ) : ℝ :=
  if 0 < c then
    if 0 ≤ b then c * A ^ 2 / (2 * d * a ^ 2)
    else c * d * A ^ 2 / (2 * (a * d + b * c) ^ 2)
  else 0

private noncomputable def quadOutTerm (m00 m00p m01 m10 m11 m11p A B : ℝ) : ℝ :=
  quadMMTerm m00 m01 m10 m11 A B + mixedOutTerm m00 m01 m10 m11p A +
    mixedOutTerm m11 m10 m01 m00p B

private def mixedRegion (a b c d A B : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a * p.1 + b * p.2 < A ∧ -c * p.1 + d * p.2 < -B}

private theorem volume_mixedRegion_le {a b c d A B : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hdet : 0 < a * d + b * c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume (mixedRegion a b c d A B) ≤ ENNReal.ofReal (mixedOutTerm a b c d A) ∧
      0 ≤ mixedOutTerm a b c d A := by
  refine ⟨?_, by
    unfold mixedOutTerm
    split_ifs <;> positivity⟩
  unfold mixedOutTerm
  by_cases hc : 0 < c
  · simp only [hc, ↓reduceIte]
    have triangle {U : ℝ} (hU : 0 ≤ U) (hcut : ∀ p ∈ mixedRegion a b c d A B, p.1 < U) :
        volume (mixedRegion a b c d A B) ≤ ENNReal.ofReal (c / d * U ^ 2 / 2) := by
      refine (measure_mono ?_).trans ((volume_between_linear_le (U₀ := 0) (U₁ := U) (α₀ := 0)
        (β₀ := 0) (α₁ := 0) (β₁ := c / d) hU fun u hu _ => by
          simp only [zero_mul, add_zero, zero_add]
          positivity).trans_eq (congrArg ENNReal.ofReal (by ring)))
      exact fun p hp => ⟨hp.1, hcut p hp, by linarith [hp.2.1], by
        rw [zero_add, div_mul_eq_mul_div, lt_div_iff₀ hd]
        linarith [hp.2.2.2]⟩
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte]
      exact (triangle (U := A / a) (by positivity) fun p ⟨_, hp2, h1, _⟩ =>
        (lt_div_iff₀ ha).mpr (by nlinarith only [hb, hp2, h1])).trans_eq
        (congrArg ENNReal.ofReal (by field_simp [ha.ne', hd.ne']))
    · simp only [hb, ↓reduceIte]
      exact (triangle (U := d * A / (a * d + b * c)) (by positivity) fun p ⟨_, _, h1, h2⟩ =>
        (lt_div_iff₀ hdet).mpr (by nlinarith only [hd, h1, h2, hB, not_le.mp hb])).trans_eq
        (congrArg ENNReal.ofReal (by field_simp [hd.ne', hdet.ne']))
  · simp only [hc, ↓reduceIte]
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    exact fun p ⟨hp1, hp2, _, h2⟩ => by nlinarith only [hd, hB, hp1, hp2, h2, not_lt.mp hc]

private theorem volume_quad_half_triangle_le {a b c d A B : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hb : 0 ≤ b) (hc : c ≤ 0) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a * p.1 + b * p.2 < A ∧ c * p.1 + d * p.2 < B} ≤
      ENNReal.ofReal (A * B / (a * d) + (-c) * A ^ 2 / (2 * d * a ^ 2)) := by
  refine (measure_mono ?_).trans
    ((volume_between_linear_le (U₀ := 0) (U₁ := A / a) (α₀ := 0) (β₀ := 0)
      (α₁ := B / d) (β₁ := -c / d) (by positivity) fun u hu0 _ => by
      have : 0 ≤ -c := neg_nonneg.mpr hc
      simp only [zero_mul, add_zero]
      positivity).trans_eq (congrArg ENNReal.ofReal (by
      field_simp [ha.ne', hd.ne']
      ring)))
  rintro p ⟨hp1, hp2, h1, h2⟩
  refine ⟨hp1, (lt_div_iff₀ ha).mpr (by nlinarith only [hb, hp2, h1]), by linarith, ?_⟩
  rw [show B / d + -c / d * p.1 = (B - c * p.1) / d by ring, lt_div_iff₀ hd]
  linarith

private theorem volume_quadrantRectSet_le_out {m00 m00p : ℝ} (m01 m10 : ℝ) {m11 m11p A B : ℝ}
    (hm00 : 0 < m00) (hm00p : 0 < m00p) (hm11 : 0 < m11) (hm11p : 0 < m11p)
    (hdM : 0 < m00 * m11 - m01 * m10)
    (hdN2 : 0 < m00 * m11p + m01 * m10) (hdN1 : 0 < m00p * m11 + m01 * m10)
    (hdNN : 0 < m00p * m11p - m01 * m10) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) ≤
      ENNReal.ofReal (quadOutTerm m00 m00p m01 m10 m11 m11p A B) ∧
    0 ≤ quadOutTerm m00 m00p m01 m10 m11 m11p A B := by
  let MM : Set (ℝ × ℝ) :=
    {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B}
  have hcover : quadrantRectSet m00 m00p m01 m10 m11 m11p A B ⊆
      (MM ∪ mixedRegion m00 m01 m10 m11p A B) ∪ Prod.swap ⁻¹' mixedRegion m11 m10 m01 m00p B A := by
    rintro p ⟨hp1, hp2, h1 | h1, h2 | h2⟩
    · exact .inl (.inl ⟨hp1, hp2, h1, h2⟩)
    · exact .inl (.inr ⟨hp1, hp2, h1, h2⟩)
    · exact .inr ⟨hp2, hp1, (by linarith only [h2] : m11 * p.2 + m10 * p.1 < B),
        (by linarith only [h1] : -m01 * p.2 + m00p * p.1 < -A)⟩
    · have hp10 : 0 < m01 :=
        by_contra fun hc => by nlinarith only [hm00p, hp1, hp2, hA, not_lt.mp hc, h1]
      nlinarith only [hdNN, hm11p, hp10, hp1, hA, hB,
        (show (m00p * m11p - m01 * m10) * p.1 + m11p * A + m01 * B < 0 by
          nlinarith only [hm11p, hp10, h1, h2])]
  have ⟨hvMM, hnn1⟩ : volume MM ≤ ENNReal.ofReal (quadMMTerm m00 m01 m10 m11 A B) ∧
      0 ≤ quadMMTerm m00 m01 m10 m11 A B := by
    unfold quadMMTerm
    rcases le_or_gt 0 m01 with hm01 | hm01 <;> rcases le_or_gt 0 m10 with hm10 | hm10
    · simp only [hm01, hm10, and_self, ↓reduceIte]
      refine ⟨(measure_mono ?_).trans ((volume_quad_half_triangle_le hm00 hm11 hm01 le_rfl hA hB)
        |>.trans_eq (congrArg ENNReal.ofReal (by ring))), by positivity⟩
      exact fun p ⟨hp1, hp2, h1, h2⟩ => ⟨hp1, hp2, h1, by nlinarith only [hm10, hp1, h2]⟩
    · simp only [hm01, not_le.mpr hm10, hm10, and_self, and_false, ↓reduceIte]
      have : 0 ≤ -m10 := neg_nonneg.mpr hm10.le
      exact ⟨volume_quad_half_triangle_le hm00 hm11 hm01 hm10.le hA hB, by positivity⟩
    · simp only [not_le.mpr hm01, hm01, hm10, and_self, false_and, ↓reduceIte]
      rw [show MM = Prod.swap ⁻¹' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ m11 * q.1 + m10 * q.2 < B ∧
          m01 * q.1 + m00 * q.2 < A} from Set.ext fun ⟨x, y⟩ => by
            simp only [MM, mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap,
              add_comm (m11 * y), add_comm (m01 * y)]
            tauto, volume_preimage_swap]
      have : 0 ≤ -m01 := neg_nonneg.mpr hm01.le
      exact ⟨(volume_quad_half_triangle_le hm11 hm00 hm10 hm01.le hB hA).trans_eq
        (congrArg ENNReal.ofReal (by ring)), by positivity⟩
    · simp only [not_le.mpr hm01, not_le.mpr hm10, false_and, and_false, ↓reduceIte]
      have : 0 ≤ -m01 := neg_nonneg.mpr hm01.le
      have : 0 ≤ -m10 := neg_nonneg.mpr hm10.le
      exact ⟨(volume_quad_shoelace_le hm00 hm11 hdM hA hB
        (div_nonneg (by nlinarith only [hm11, hA, hm01, hB]) hdM.le)
        (div_nonneg (by nlinarith only [hm00, hB, hm10, hA]) hdM.le)).trans_eq
          (congrArg ENNReal.ofReal (by ring)), by positivity⟩
  obtain ⟨hvMN, hnn2⟩ := volume_mixedRegion_le hm00 hm11p hdN2 hA hB
  obtain ⟨hvNM, hnn3⟩ := volume_mixedRegion_le hm11 hm00p (b := m10) (c := m01) (by linarith) hB hA
  rw [← volume_preimage_swap] at hvNM
  unfold quadOutTerm
  refine ⟨?_, by positivity⟩
  rw [ENNReal.ofReal_add (by positivity) hnn3, ENNReal.ofReal_add hnn1 hnn2]
  exact (measure_mono hcover).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hvMM hvMN)) hvNM))

/-! ### Four-quadrant rational assembly -/

/-- Constant rational term in the four-quadrant planar rectangle volume upper bound. -/
@[expose] noncomputable def pairCAB (x1 x2 P detM : ℝ) : ℝ :=
  4 / ((1 - x1 ^ 2) * (1 - x2 ^ 2)) + P / ((1 - x1) * (1 - x2) * detM)

/-- Positive-branch linear rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairCxp (u2 vy x1 x2 detM : ℝ) : ℝ :=
  u2 * vy / 2 * (1 / ((1 + x2) * (1 - x1) ^ 2) + 1 / ((1 + x1) ^ 2 * (1 - x2)) +
    (1 - x2) / detM ^ 2 + 1 / (1 + x1))

/-- Negative-branch linear rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairCxm (u2 vy x1 x2 detM : ℝ) : ℝ :=
  u2 * vy / 2 * (1 / ((1 - x2) * (1 + x1) ^ 2) + 1 / ((1 - x1) ^ 2 * (1 + x2)) +
    1 / (1 + x2) + 1 / ((1 - x1) * detM))

/-- Envelope `max pairCxp pairCxm` of the linear rational planar volume coefficients. -/
@[expose] noncomputable def pairCxMax (u2 vy x1 x2 detM : ℝ) : ℝ :=
  max (pairCxp u2 vy x1 x2 detM) (pairCxm u2 vy x1 x2 detM)

/-- Nonnegativity of `pairCxMax` for nonnegative `u, v` and `|y| < 1`, `|x| ≠ 1`, `d ≠ 0`. -/
theorem pairCxMax_nonneg {u v x y d : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : |y| < 1)
    (hx : |x| ≠ 1) (hd : d ≠ 0) :
    0 ≤ pairCxMax u v x y d := by
  have ⟨h1my, h1py⟩ : 0 < 1 - y ∧ 0 < 1 + y := ⟨by linarith [(abs_lt.mp hy).2],
    by linarith [(abs_lt.mp hy).1]⟩
  unfold pairCxMax
  by_cases hxm1 : -1 < x
  · exact le_trans (by
      have : 0 < 1 + x := by linarith only [hxm1]
      unfold pairCxp
      positivity) (le_max_left _ _)
  have hxm : x < -1 := lt_of_le_of_ne (not_lt.mp hxm1) fun h => hx (by simp [h])
  have h1mx : 0 < 1 - x := by linarith only [hxm]
  by_cases hd0 : 0 < d
  · refine le_trans ?_ (le_max_right _ _)
    unfold pairCxm
    positivity
  have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd0) hd
  by_cases hd2 : d ≤ -2
  · refine le_trans ?_ (le_max_right _ _)
    have hle := one_div_le_one_div_of_le h1py
      (by nlinarith only [(abs_lt.mp hy).2, hxm, hd2] : 1 + y ≤ (1 - x) * (-d))
    rw [mul_neg, div_neg] at hle
    have : 0 ≤ 1 / (1 + y) + 1 / ((1 - x) * d) := by linarith
    unfold pairCxm
    rw [add_assoc]
    positivity
  · refine le_trans ?_ (le_max_left _ _)
    have : 0 ≤ 1 / ((1 + x) ^ 2 * (1 - y)) + (1 - y) / d ^ 2 + 1 / (1 + x) := by
      have hexp : (1 / (1 + x) + (1 - y) / (-d)) ^ 2 / (1 - y) =
          1 / ((1 + x) ^ 2 * (1 - y)) + (1 - y) / d ^ 2 + 2 / (-d) * (1 / (1 + x)) := by
        field_simp [(by linarith only [hxm] : 1 + x ≠ 0), h1my.ne', hd]
        ring
      nlinarith only [hexp, (by positivity : 0 ≤ (1 / (1 + x) + (1 - y) / (-d)) ^ 2 / (1 - y)),
        (one_le_div (by linarith only [hd_neg])).mpr (by linarith only [hd2] : -d ≤ 2),
        div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith only [hxm] : 1 + x ≤ 0)]
    unfold pairCxp
    rw [add_assoc (1 / ((1 + y) * (1 - x) ^ 2)), add_assoc (1 / ((1 + y) * (1 - x) ^ 2))]
    positivity

/-- Positive quadratic denominator `(1 + b1 * rb)^2 - b2^2 * (rb - b1 * D)^2`. -/
@[expose] noncomputable def pairQp (b1 b2 rb D : ℝ) : ℝ :=
  (1 + b1 * rb) ^ 2 - b2 ^ 2 * (rb - b1 * D) ^ 2

/-- Negative quadratic denominator `(1 - b1 * rb)^2 - b2^2 * (rb + b1 * D)^2`. -/
@[expose] noncomputable def pairQm (b1 b2 rb D : ℝ) : ℝ :=
  (1 - b1 * rb) ^ 2 - b2 ^ 2 * (rb + b1 * D) ^ 2

/-- Bilinear cross-term rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairCxe (b1 b2 rb D : ℝ) : ℝ :=
  2 * (1 + b1 * rb) / pairQp b1 b2 rb D + 2 * (1 - b1 * rb) / pairQm b1 b2 rb D

/-- Quadratic `ξ^2` rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairAbsCx2 (b1 b2 rb vy D : ℝ) : ℝ :=
  4 * |b1| * |b2| * rb * vy * (1 + b2 ^ 2 * D) / (pairQp b1 b2 rb D * pairQm b1 b2 rb D)

/-- Quadratic `η^2` rational coefficient in the planar rectangle volume bound. -/
@[expose] noncomputable def pairAbsCe2 (b1 b2 rb vx D : ℝ) : ℝ :=
  4 * |b1| * |b2| * rb * vx * (1 + b1 ^ 2 * D) / (pairQp b1 b2 rb D * pairQm b1 b2 rb D)

private theorem volume_preimage_neg_neg {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    volume ((Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) ⁻¹' S) = volume S := by
  have hmp : MeasurePreserving (Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  exact hmp.measure_preimage hS.nullMeasurableSet

private theorem volume_planarRectSet_neg_b (b1 b2 rb vx vy ξ η : ℝ) :
    volume (planarRectSet b1 b2 rb vx vy ξ η) =
      volume (planarRectSet (-b1) (-b2) rb vx vy ξ η) :=
  (show planarRectSet b1 b2 rb vx vy ξ η = (Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) ⁻¹'
      planarRectSet (-b1) (-b2) rb vx vy ξ η from Set.ext fun ⟨_, _⟩ => by
    simp only [planarRectSet, mem_ofPred_eq, mem_preimage, Prod.map_apply, abs_neg]
    ring_nf) ▸ volume_preimage_neg_neg (measurableSet_planarRectSet _ _ _ _ _ _ _)

private theorem volume_planarRectSet_neg_xi (b1 b2 rb vx vy ξ η : ℝ) :
    volume (planarRectSet b1 b2 rb vx vy ξ η) =
      volume (planarRectSet b1 b2 rb vx vy (-ξ) (-η)) :=
  (show planarRectSet b1 b2 rb vx vy ξ η = (Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) ⁻¹'
      planarRectSet b1 b2 rb vx vy (-ξ) (-η) from Set.ext fun ⟨_, _⟩ => by
    simp only [planarRectSet, mem_ofPred_eq, mem_preimage, Prod.map_apply, abs_neg]
    rw [← abs_neg (ξ - _ + _), ← abs_neg (η + _ - _)]
    ring_nf) ▸ volume_preimage_neg_neg (measurableSet_planarRectSet _ _ _ _ _ _ _)

private theorem planarRectSet_neg_eta (b1 b2 rb vx vy ξ η : ℝ) :
    planarRectSet b1 b2 rb vx vy ξ η = planarRectSet b1 (-b2) rb vx vy ξ (-η) :=
  Set.ext fun ⟨_, _⟩ => by
    simp only [planarRectSet, mem_ofPred_eq]
    rw [← abs_neg (η + _ - _)]
    ring_nf

private theorem volume_planarRectSet_abs_xi (b1 b2 rb vx vy ξ η : ℝ) :
    ∃ bb2 : ℝ, (bb2 = b2 ∨ bb2 = -b2) ∧
      bb2 * |ξ| * |η| = b2 * ξ * η ∧
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet b1 bb2 rb vx vy |ξ| |η|) := by
  rcases le_or_gt 0 ξ with hξ | hξ <;> rcases le_or_gt 0 η with hη | hη
  · exact ⟨b2, .inl rfl, by rw [abs_of_nonneg hξ, abs_of_nonneg hη],
      by rw [abs_of_nonneg hξ, abs_of_nonneg hη]⟩
  · refine ⟨-b2, .inr rfl, ?_, by rw [abs_of_nonneg hξ, abs_of_neg hη, planarRectSet_neg_eta]⟩
    rw [abs_of_nonneg hξ, abs_of_neg hη]
    ring
  · refine ⟨-b2, .inr rfl, ?_, by rw [abs_of_neg hξ, abs_of_nonneg hη,
      volume_planarRectSet_neg_xi, planarRectSet_neg_eta, neg_neg]⟩
    rw [abs_of_neg hξ, abs_of_nonneg hη]
    ring
  · refine ⟨b2, .inl rfl, ?_, by rw [abs_of_neg hξ, abs_of_neg hη, volume_planarRectSet_neg_xi]⟩
    rw [abs_of_neg hξ, abs_of_neg hη]
    ring

private theorem volume_planarRectSet_eq_sign (b1 b2 rb vx vy ξ η : ℝ) :
    (0 ≤ b1 * b2 * ξ * η →
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet |b1| |b2| rb vx vy |ξ| |η|)) ∧
    (b1 * b2 * ξ * η ≤ 0 →
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet |b1| (-|b2|) rb vx vy |ξ| |η|)) := by
  obtain ⟨c2, hc2_abs, hprod_b, hv_b⟩ : ∃ c2, |c2| = |b2| ∧ |b1| * c2 = b1 * b2 ∧
      volume (planarRectSet b1 b2 rb vx vy ξ η) = volume (planarRectSet |b1| c2 rb vx vy ξ η) :=
    (le_or_gt 0 b1).elim (fun h => ⟨b2, rfl, by rw [abs_of_nonneg h], by rw [abs_of_nonneg h]⟩)
      fun h => ⟨-b2, abs_neg b2, by
        rw [abs_of_neg h]
        ring, abs_of_neg h ▸ volume_planarRectSet_neg_b b1 b2 rb vx vy ξ η⟩
  obtain ⟨c2', hc2'_cases, hprod_z, hv_z⟩ := volume_planarRectSet_abs_xi |b1| c2 rb vx vy ξ η
  have hc2'_abs : |c2'| = |b2| := by rcases hc2'_cases with rfl | rfl <;> simp [hc2_abs]
  have hprod_all : |b1| * |ξ| * |η| * c2' = b1 * b2 * ξ * η := by
    rw [show |b1| * |ξ| * |η| * c2' = |b1| * (c2' * |ξ| * |η|) by ring, hprod_z,
      show |b1| * (c2 * ξ * η) = (|b1| * c2) * ξ * η by ring, hprod_b]
  have hflip_zero (h0 : |b1| * |ξ| * |η| = 0) :
      volume (planarRectSet |b1| c2' rb vx vy |ξ| |η|) =
        volume (planarRectSet |b1| (-c2') rb vx vy |ξ| |η|) := by
    rcases mul_eq_zero.mp h0 with h12 | hη0
    · rcases mul_eq_zero.mp h12 with hb0 | hξ0
      · simpa [hb0] using volume_planarRectSet_neg_b 0 c2' rb vx vy |ξ| |η|
      · rw [hξ0, volume_planarRectSet_neg_xi, planarRectSet_neg_eta, neg_zero, neg_neg]
    · rw [hη0, planarRectSet_neg_eta, neg_zero]
  have hnn : 0 ≤ |b1| * |ξ| * |η| := by positivity
  rw [hv_b, hv_z, ← hc2'_abs, ← hprod_all]
  exact ⟨fun hp => (le_or_gt 0 c2').elim (fun hc => by rw [abs_of_nonneg hc]) fun hc => by
      rw [abs_of_neg hc, hflip_zero (by nlinarith only [hnn, hp, hc])],
    fun hm => (le_or_gt c2' 0).elim (fun hc => by rw [abs_of_nonpos hc, neg_neg]) fun hc => by
      rw [abs_of_pos hc, hflip_zero (by nlinarith only [hnn, hm, hc])]⟩

private theorem volume_planarRectSet_le_sum_quadrants (b1 bb2 rb vx vy A B : ℝ) :
    volume (planarRectSet b1 bb2 rb vx vy A B) ≤
      volume (quadrantRectSet (1 + b1 * rb) (1 - b1 * rb) (-b1 * vx) (-bb2 * vy)
        (1 + bb2 * rb) (1 - bb2 * rb) A B) +
      volume (quadrantRectSet (1 + b1 * rb) (1 - b1 * rb) (b1 * vx) (-bb2 * vy)
        (1 - bb2 * rb) (1 + bb2 * rb) A B) +
      volume (quadrantRectSet (1 - b1 * rb) (1 + b1 * rb) (-b1 * vx) (bb2 * vy)
        (1 + bb2 * rb) (1 - bb2 * rb) A B) +
      volume (quadrantRectSet (1 - b1 * rb) (1 + b1 * rb) (b1 * vx) (bb2 * vy)
        (1 - bb2 * rb) (1 + bb2 * rb) A B) := by
  let Q (s1 s2 : ℝ) := quadrantRectSet (1 + s1 * b1 * rb) (1 - s1 * b1 * rb)
    (-s2 * b1 * vx) (-s1 * bb2 * vy) (1 + s2 * bb2 * rb) (1 - s2 * bb2 * rb) A B
  let f (s1 s2 : ℝ) : ℝ × ℝ → ℝ × ℝ := Prod.map (s1 * ·) (s2 * ·)
  have hmem {s1 s2 x y : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
      (hx0 : 0 ≤ s1 * x) (hy0 : 0 ≤ s2 * y) (h : (x, y) ∈ planarRectSet b1 bb2 rb vx vy A B) :
      f s1 s2 (x, y) ∈ Q s1 s2 := by
    have habs {s z : ℝ} (hs : s = 1 ∨ s = -1) (hz : 0 ≤ s * z) : |z| = s * z :=
      hs.elim (fun h => h ▸ (abs_of_nonneg (by simpa [h] using hz)).trans (one_mul z).symm)
        fun h => h ▸ (abs_of_nonpos (by simpa [h] using hz)).trans (neg_one_mul z).symm
    have hx := lt_abs.mp (habs hs1 hx0 ▸ h.1)
    have hy := lt_abs.mp (habs hs2 hy0 ▸ h.2)
    dsimp only [Q, f, Prod.map]
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      exact ⟨hx0, hy0, hx.imp (fun h => by linarith) (fun h => by linarith),
        hy.imp (fun h => by linarith) (fun h => by linarith)⟩
  have hcover : planarRectSet b1 bb2 rb vx vy A B ⊆
      ((f 1 1 ⁻¹' Q 1 1 ∪ f 1 (-1) ⁻¹' Q 1 (-1)) ∪ f (-1) 1 ⁻¹' Q (-1) 1) ∪
        f (-1) (-1) ⁻¹' Q (-1) (-1) := fun ⟨x, y⟩ hxy =>
    (le_or_gt 0 x).elim (fun hx => (le_or_gt 0 y).elim
      (fun hy => .inl (.inl (.inl (hmem (.inl rfl) (.inl rfl) (by linarith) (by linarith) hxy))))
      fun hy => .inl (.inl (.inr (hmem (.inl rfl) (.inr rfl) (by linarith) (by linarith) hxy))))
      fun hx => (le_or_gt 0 y).elim
        (fun hy => .inl (.inr (hmem (.inr rfl) (.inl rfl) (by linarith) (by linarith) hxy)))
        fun hy => .inr (hmem (.inr rfl) (.inr rfl) (by linarith) (by linarith) hxy)
  have hpre {s1 s2 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
      volume (f s1 s2 ⁻¹' Q s1 s2) = volume (Q s1 s2) :=
    have hmp {s : ℝ} (hs : s = 1 ∨ s = -1) : MeasurePreserving (s * ·) volume volume :=
      hs.elim (fun h => h ▸ (funext one_mul : (fun x : ℝ => (1 : ℝ) * x) = id) ▸
        MeasurePreserving.id volume) fun h => h ▸ by
        simpa only [neg_one_mul] using Measure.measurePreserving_neg volume
    (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ (hmp hs1).prod (hmp hs2)).measure_preimage
      (measurableSet_quadrantRectSet _ _ _ _ _ _ _ _).nullMeasurableSet
  refine (measure_mono hcover).trans (((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)).trans_eq ?_)
  rw [hpre (.inl rfl) (.inl rfl), hpre (.inl rfl) (.inr rfl), hpre (.inr rfl) (.inl rfl),
    hpre (.inr rfl) (.inr rfl)]
  simp only [Q, one_mul, neg_one_mul, neg_neg, show ∀ x y : ℝ, 1 + -x * y = 1 - x * y from
    fun _ _ => by ring, show ∀ x y : ℝ, 1 - -x * y = 1 + x * y from fun _ _ => by ring]

private theorem quadOutTerm_swap (m00 m00p m01 m10 m11 m11p A B : ℝ) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B =
      quadOutTerm m11 m11p m10 m01 m00 m00p B A := by
  unfold quadOutTerm quadMMTerm
  rcases le_or_gt 0 m01 with h01 | h01 <;> rcases le_or_gt 0 m10 with h10 | h10 <;>
    simp only [h01, h10, not_le.mpr, and_self, and_true, and_false, false_and, ↓reduceIte] <;> ring

private theorem if_pos_mul_div_le {c C1 C2 X : ℝ} (hc : 0 ≤ c) :
    (if 0 < c then c * X / (2 * C1 * C2) else 0) ≤ c / 2 * (1 / (C1 * C2)) * X := by
  split_ifs with h
  · exact le_of_eq (by ring)
  · rw [le_antisymm (not_lt.mp h) hc]
    simp

private theorem quadOutTerm_le_of_nonneg_nonneg {m00 m00p m01 m10 m11 m11p A B : ℝ}
    (hm01 : 0 ≤ m01) (hm10 : 0 ≤ m10) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B ≤
      A * B / (m00 * m11) + m10 / 2 * (1 / (m11p * m00 ^ 2)) * A ^ 2 +
        m01 / 2 * (1 / (m00p * m11 ^ 2)) * B ^ 2 := by
  unfold quadOutTerm quadMMTerm mixedOutTerm
  simp only [hm01, hm10, and_self, ↓reduceIte]
  linarith only [if_pos_mul_div_le (C1 := m11p) (C2 := m00 ^ 2) (X := A ^ 2) hm10,
    if_pos_mul_div_le (C1 := m00p) (C2 := m11 ^ 2) (X := B ^ 2) hm01]

private theorem quadOutTerm_le_of_nonneg_nonpos {m00 m00p m01 m10 m11 m11p A B D : ℝ}
    (hm00p : 0 < m00p) (hm01 : 0 ≤ m01) (hm10 : m10 ≤ 0)
    (hD : 0 < D) (hD1 : D ≤ m00p * m11 + m01 * m10) (hD2 : D ≤ m00p * m11) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B ≤
      A * B / (m00 * m11) + (-m10) / 2 * (1 / (m11 * m00 ^ 2)) * A ^ 2 +
        m01 / 2 * (m00p / D ^ 2) * B ^ 2 := by
  unfold quadOutTerm quadMMTerm mixedOutTerm
  simp only [not_lt.mpr hm10, not_lt.mpr hm01, hm01, true_and, false_and, ↓reduceIte, add_zero]
  refine (add_le_add (b := A * B / (m00 * m11) + (-m10) / 2 * (1 / (m11 * m00 ^ 2)) * A ^ 2)
    (d := m01 / 2 * (m00p / D ^ 2) * B ^ 2) ?_ ?_).trans_eq (by ring)
  · split_ifs with hc1 hc2
    · rw [le_antisymm hm10 hc1]
      simp
    · exact le_of_eq (by ring)
    · exact (hc2 (lt_of_not_ge hc1)).elim
  · split_ifs with hc1 hc2
    · rw [show m01 * B ^ 2 / (2 * m00p * m11 ^ 2) =
          m01 / 2 * (m00p / (m00p * m11) ^ 2) * B ^ 2 by field_simp [hm00p.ne'] ]
      gcongr
    · rw [mul_comm m11 m00p, mul_comm m10 m01,
        show m01 * m00p * B ^ 2 / (2 * (m00p * m11 + m01 * m10) ^ 2) =
          m01 / 2 * (m00p / (m00p * m11 + m01 * m10) ^ 2) * B ^ 2 by
            field_simp [(hD.trans_le hD1).ne'] ]
      gcongr
    · positivity

private theorem quadOutTerm_le_of_nonpos_nonpos {m00 m00p m01 m10 m11 m11p A B D : ℝ}
    (hm00 : 0 < m00) (hm11 : 0 < m11) (hm01 : m01 ≤ 0) (hm10 : m10 ≤ 0)
    (hD : 0 < D) (hD_le : D ≤ m00 * m11 - m01 * m10) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B ≤
      A * B / (m00 * m11 - m01 * m10) +
        (-m10) / 2 * (1 / (m00 * D)) * A ^ 2 +
        (-m01) / 2 * (1 / (m11 * D)) * B ^ 2 := by
  unfold quadOutTerm quadMMTerm mixedOutTerm
  simp only [not_lt.mpr hm01, not_lt.mpr hm10, ↓reduceIte, add_zero]
  have hd_le_prod : D ≤ m00 * m11 := by nlinarith only [hD_le, hm01, hm10]
  have hdiv {c a d X : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hle : D ≤ d) :
      c * X ^ 2 / (2 * a * d) ≤ c / 2 * (1 / (a * D)) * X ^ 2 := by
    rw [show c * X ^ 2 / (2 * a * d) = c / 2 * (1 / (a * d)) * X ^ 2 by ring]
    gcongr
  split_ifs with hc1 hc2 hc3
  · simp [le_antisymm hm01 hc1.1, le_antisymm hm10 hc1.2]
  · simp only [le_antisymm hm01 hc2.1, zero_mul, sub_zero, neg_zero, zero_div, add_zero]
    linarith only [hdiv (X := A) (neg_nonneg.mpr hm10) hm00 hd_le_prod,
      show (-m10) * A ^ 2 / (2 * m11 * m00 ^ 2) = (-m10) * A ^ 2 / (2 * m00 * (m00 * m11)) by ring]
  · simp only [le_antisymm hm10 hc3.2, mul_zero, sub_zero, neg_zero, zero_div, zero_mul, add_zero]
    linarith only [hdiv (d := m11 * m00) (X := B) (neg_nonneg.mpr hm01) hm11
        (by linarith only [hd_le_prod]),
      show (-m01) * B ^ 2 / (2 * m00 * m11 ^ 2) = (-m01) * B ^ 2 / (2 * m11 * (m11 * m00)) by ring]
  · linarith only [hdiv (X := A) (neg_nonneg.mpr hm10) hm00 hD_le,
      hdiv (X := B) (neg_nonneg.mpr hm01) hm11 hD_le]

private theorem quadOut_pos_bounds {u1 u2 rb vx vy x1 x2 P detM A B : ℝ}
    (hu1_nn : 0 ≤ u1) (hu2_nn : 0 ≤ u2) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (h1mx1 : 0 < 1 - x1) (h1px1 : 0 < 1 + x1)
    (h1mx2 : 0 < 1 - x2) (h1px2 : 0 < 1 + x2) (hdetM : 0 < detM)
    (hdpp_ge_one : 1 ≤ (1 + x1) * (1 + x2) - P)
    (hx1_def : u1 * rb = x1) (hx2_def : u2 * rb = x2)
    (hP_def : u1 * u2 * vx * vy = P) (hdet_def : (1 - x1) * (1 - x2) - P = detM) :
    quadOutTerm (1 + u1 * rb) (1 - u1 * rb) (-u1 * vx) (-u2 * vy)
        (1 + u2 * rb) (1 - u2 * rb) A B ≤
      A * B / ((1 + x1) * (1 + x2) - P) +
        u2 * vy / 2 * (1 / (1 + x1)) * A ^ 2 +
        u1 * vx / 2 * (1 / (1 + x2)) * B ^ 2 ∧
    quadOutTerm (1 + u1 * rb) (1 - u1 * rb) (u1 * vx) (-u2 * vy)
        (1 - u2 * rb) (1 + u2 * rb) A B ≤
      A * B / ((1 + x1) * (1 - x2)) +
        u2 * vy / 2 * (1 / ((1 - x2) * (1 + x1) ^ 2)) * A ^ 2 +
        u1 * vx / 2 * ((1 - x1) / detM ^ 2) * B ^ 2 ∧
    quadOutTerm (1 - u1 * rb) (1 + u1 * rb) (-u1 * vx) (u2 * vy)
        (1 + u2 * rb) (1 - u2 * rb) A B ≤
      A * B / ((1 - x1) * (1 + x2)) +
        u2 * vy / 2 * ((1 - x2) / detM ^ 2) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 - x1) * (1 + x2) ^ 2)) * B ^ 2 ∧
    quadOutTerm (1 - u1 * rb) (1 + u1 * rb) (u1 * vx) (u2 * vy)
        (1 - u2 * rb) (1 + u2 * rb) A B ≤
      A * B / ((1 - x1) * (1 - x2)) +
        u2 * vy / 2 * (1 / ((1 + x2) * (1 - x1) ^ 2)) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 + x1) * (1 - x2) ^ 2)) * B ^ 2 := by
  have hu1v_nn : 0 ≤ u1 * vx := mul_nonneg hu1_nn hvx
  have hu2v_nn : 0 ≤ u2 * vy := mul_nonneg hu2_nn hvy
  have hP_mm : -u1 * vx * (-u2 * vy) = P := hP_def ▸ by ring
  have hdet_eq : (1 - x1) * (1 - x2) + u1 * vx * (-u2 * vy) = detM := by
    rw [← hdet_def, ← hP_def]
    ring
  rw [hx1_def, hx2_def]
  refine ⟨(quadOutTerm_le_of_nonpos_nonpos h1px1 h1px2 (by linarith) (by linarith) one_pos
      (hP_mm.symm ▸ hdpp_ge_one)).trans_eq (hP_mm ▸ by ring),
    (quadOutTerm_le_of_nonneg_nonpos h1mx1 hu1v_nn (by linarith) hdetM hdet_eq.ge
      (by nlinarith only [hdet_def, hP_def, hu1v_nn, hu2v_nn])).trans_eq (by ring),
    quadOutTerm_swap .. ▸ (quadOutTerm_le_of_nonneg_nonpos h1mx2 hu2v_nn (by linarith) hdetM
      (by linarith only [hdet_eq]) (by nlinarith only [hdet_def, hP_def, hu1v_nn, hu2v_nn]))
      |>.trans_eq (by ring), (quadOutTerm_le_of_nonneg_nonneg hu1v_nn hu2v_nn).trans_eq (by ring)⟩

private theorem quadOut_neg_bounds {u1 u2 rb vx vy x1 x2 P detM A B : ℝ}
    (hu1_nn : 0 ≤ u1) (hu2_nn : 0 ≤ u2) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1_nn : 0 ≤ x1) (hx2_nn : 0 ≤ x2) (h1mx1 : 0 < 1 - x1)
    (h1mx2 : 0 < 1 - x2) (hdetM : 0 < detM)
    (hP_le_2x : P ≤ 2 * x1 * x2)
    (hx1_def : u1 * rb = x1) (hx2_def : u2 * rb = x2)
    (hP_def : u1 * u2 * vx * vy = P) (hdet_def : (1 - x1) * (1 - x2) - P = detM) :
    quadOutTerm (1 + u1 * rb) (1 - u1 * rb) (-u1 * vx) (-(-u2) * vy)
        (1 + -u2 * rb) (1 - -u2 * rb) A B ≤
      A * B / ((1 + x1) * (1 - x2)) +
        u2 * vy / 2 * (1 / (1 + x2)) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 + x1) * (1 - x2) ^ 2)) * B ^ 2 ∧
    quadOutTerm (1 + u1 * rb) (1 - u1 * rb) (u1 * vx) (-(-u2) * vy)
        (1 - -u2 * rb) (1 + -u2 * rb) A B ≤
      A * B / ((1 + x1) * (1 + x2)) +
        u2 * vy / 2 * (1 / ((1 - x2) * (1 + x1) ^ 2)) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 - x1) * (1 + x2) ^ 2)) * B ^ 2 ∧
    quadOutTerm (1 - u1 * rb) (1 + u1 * rb) (-u1 * vx) ((-u2) * vy)
        (1 + -u2 * rb) (1 - -u2 * rb) A B ≤
      A * B / detM +
        u2 * vy / 2 * (1 / ((1 - x1) * detM)) * A ^ 2 +
        u1 * vx / 2 * (1 / ((1 - x2) * detM)) * B ^ 2 ∧
    quadOutTerm (1 - u1 * rb) (1 + u1 * rb) (u1 * vx) ((-u2) * vy)
        (1 - -u2 * rb) (1 + -u2 * rb) A B ≤
      A * B / ((1 - x1) * (1 + x2)) +
        u2 * vy / 2 * (1 / ((1 - x1) ^ 2 * (1 + x2))) * A ^ 2 +
        u1 * vx / 2 * (1 / (1 + x1)) * B ^ 2 := by
  have hu1v_nn : 0 ≤ u1 * vx := mul_nonneg hu1_nn hvx
  have hu2v_nn : 0 ≤ u2 * vy := mul_nonneg hu2_nn hvy
  have hdet_eq : (1 - x1) * (1 - x2) - -u1 * vx * ((-u2) * vy) = detM := by
    rw [← hdet_def, ← hP_def]
    ring
  have hnegP : u1 * vx * ((-u2) * vy) = -P := hP_def ▸ by ring
  have hdiag {a b c d X Y : ℝ} (h1ma : 0 < 1 - a) (h1pa : 0 < 1 + a)
      (hb_nn : 0 ≤ b) (hc : 0 ≤ c) (hd : d ≤ 0) (hcd : c * d = -P) (hP2 : P ≤ 2 * a * b) :
      quadOutTerm (1 - a) (1 + a) c d (1 + b) (1 - b) X Y ≤
        X * Y / ((1 - a) * (1 + b)) + (-d) / 2 * (1 / ((1 - a) ^ 2 * (1 + b))) * X ^ 2 +
          c / 2 * (1 / (1 + a)) * Y ^ 2 :=
    (quadOutTerm_le_of_nonneg_nonpos h1pa hc hd h1pa
      (by linarith only [hcd, hP2, (show 2 * a * b ≤ (1 + a) * b by nlinarith only [hb_nn, h1ma])] :
        1 + a ≤ (1 + a) * (1 + b) + c * d) (by nlinarith only [hb_nn, h1pa])).trans_eq (by
      field_simp [h1pa.ne'])
  rw [hx1_def, show 1 + -u2 * rb = 1 - x2 by linarith only [hx2_def],
    show 1 - -u2 * rb = 1 + x2 by linarith only [hx2_def], show -(-u2) * vy = u2 * vy by ring]
  refine ⟨quadOutTerm_swap .. ▸ (hdiag h1mx2 (by linarith only [hx2_nn]) hx1_nn hu2v_nn
      (by linarith) (by linarith only [hnegP]) (by linarith only [hP_le_2x])).trans_eq (by ring),
    (quadOutTerm_le_of_nonneg_nonneg hu1v_nn hu2v_nn).trans_eq (by ring),
    (quadOutTerm_le_of_nonpos_nonpos h1mx1 h1mx2 (by linarith) (by linarith) hdetM
      hdet_eq.ge).trans_eq (hdet_eq ▸ by ring),
    (hdiag h1mx1 (by linarith only [hx1_nn]) hx2_nn hu1v_nn (by linarith) hnegP hP_le_2x).trans_eq
      (by ring)⟩

private theorem pairCAB_bounds {x1 x2 P detM : ℝ}
    (hx1_nn : 0 ≤ x1) (hx2_nn : 0 ≤ x2) (h1mx1 : 0 < 1 - x1) (h1px1 : 0 < 1 + x1)
    (h1mx2 : 0 < 1 - x2) (h1px2 : 0 < 1 + x2) (hP_nn : 0 ≤ P) (hdetM : 0 < detM)
    (hdpp_pos : 0 < (1 + x1) * (1 + x2) - P) (hdet_def : (1 - x1) * (1 - x2) - P = detM) :
    1 / ((1 + x1) * (1 + x2)) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / detM = pairCAB x1 x2 P detM ∧
    1 / ((1 + x1) * (1 + x2) - P) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / ((1 - x1) * (1 - x2)) ≤ pairCAB x1 x2 P detM := by
  have hcAB_eq : 1 / ((1 + x1) * (1 + x2)) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / detM = pairCAB x1 x2 P detM := by
    unfold pairCAB
    field_simp [h1px1.ne', h1mx1.ne', h1px2.ne', h1mx2.ne',
      (by nlinarith only [hx1_nn, h1mx1] : (1 - x1 ^ 2) ≠ 0),
      (by nlinarith only [hx2_nn, h1mx2] : (1 - x2 ^ 2) ≠ 0), hdetM.ne']
    rw [← hdet_def]
    ring
  refine ⟨hcAB_eq, ?_⟩
  rw [← hcAB_eq]
  set a := (1 - x1) * (1 - x2)
  set b := (1 + x1) * (1 + x2)
  have ha : 0 < a := mul_pos h1mx1 h1mx2
  have hb : 0 < b := mul_pos h1px1 h1px2
  have hdiff : 1 / (b - P) - 1 / b ≤ 1 / detM - 1 / a := by
    rw [show 1 / (b - P) - 1 / b = P / (b * (b - P)) by
        field_simp [hb.ne', hdpp_pos.ne']
        ring, show 1 / detM - 1 / a = P / (a * detM) by
        field_simp [ha.ne', hdetM.ne']
        rw [← hdet_def]
        ring]
    gcongr
    · nlinarith only [hx1_nn, hx2_nn]
    · nlinarith only [hx1_nn, hx2_nn, hdet_def]
  linarith only [hdiff]

private theorem volume_planarRectSet_le_of_quad_bounds {b1 b2 rb vx vy A B q1 q2 q3 q4 : ℝ}
    (h1pb1 : 0 < 1 + b1 * rb) (h1mb1 : 0 < 1 - b1 * rb)
    (h1pb2 : 0 < 1 + b2 * rb) (h1mb2 : 0 < 1 - b2 * rb)
    (hd1 : 0 < (1 + b1 * rb) * (1 + b2 * rb) - b1 * b2 * vx * vy)
    (hd2 : 0 < (1 + b1 * rb) * (1 - b2 * rb) + b1 * b2 * vx * vy)
    (hd3 : 0 < (1 - b1 * rb) * (1 + b2 * rb) + b1 * b2 * vx * vy)
    (hd4 : 0 < (1 - b1 * rb) * (1 - b2 * rb) - b1 * b2 * vx * vy)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq1 : quadOutTerm (1 + b1 * rb) (1 - b1 * rb) (-b1 * vx) (-b2 * vy)
        (1 + b2 * rb) (1 - b2 * rb) A B ≤ q1)
    (hq2 : quadOutTerm (1 + b1 * rb) (1 - b1 * rb) (b1 * vx) (-b2 * vy)
        (1 - b2 * rb) (1 + b2 * rb) A B ≤ q2)
    (hq3 : quadOutTerm (1 - b1 * rb) (1 + b1 * rb) (-b1 * vx) (b2 * vy)
        (1 + b2 * rb) (1 - b2 * rb) A B ≤ q3)
    (hq4 : quadOutTerm (1 - b1 * rb) (1 + b1 * rb) (b1 * vx) (b2 * vy)
        (1 - b2 * rb) (1 + b2 * rb) A B ≤ q4) :
    volume (planarRectSet b1 b2 rb vx vy A B) ≤ ENNReal.ofReal (q1 + q2 + q3 + q4) := by
  have mk {m00 m00p m01 m10 m11 m11p q : ℝ}
      (hm00 : 0 < m00) (hm00p : 0 < m00p) (hm11 : 0 < m11) (hm11p : 0 < m11p)
      (h1 : 0 < m00 * m11 - m01 * m10 := by linarith)
      (h2 : 0 < m00 * m11p + m01 * m10 := by linarith)
      (h3 : 0 < m00p * m11 + m01 * m10 := by linarith)
      (h4 : 0 < m00p * m11p - m01 * m10 := by linarith)
      (hq : quadOutTerm m00 m00p m01 m10 m11 m11p A B ≤ q) :
      volume (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) ≤ ENNReal.ofReal q ∧ 0 ≤ q :=
    let ⟨hv, hn⟩ := volume_quadrantRectSet_le_out m01 m10 hm00 hm00p hm11 hm11p h1 h2 h3 h4 hA hB
    ⟨hv.trans (ENNReal.ofReal_le_ofReal hq), hn.trans hq⟩
  obtain ⟨h1, hn1⟩ := mk h1pb1 h1mb1 h1pb2 h1mb2 (hq := hq1)
  obtain ⟨h2, hn2⟩ := mk h1pb1 h1mb1 h1mb2 h1pb2 (hq := hq2)
  obtain ⟨h3, hn3⟩ := mk h1mb1 h1pb1 h1pb2 h1mb2 (hq := hq3)
  obtain ⟨h4, hn4⟩ := mk h1mb1 h1pb1 h1mb2 h1pb2 (hq := hq4)
  refine (volume_planarRectSet_le_sum_quadrants b1 b2 rb vx vy A B).trans ?_
  rw [ENNReal.ofReal_add (by positivity) hn4, ENNReal.ofReal_add (by positivity) hn3,
    ENNReal.ofReal_add hn1 hn2]
  gcongr

private theorem volume_planarRectSet_le_out_signed {b1 b2 rb vx vy : ℝ}
    (hrb : 0 < rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1) (hx2 : |b2| * rb < 1)
    (hvxy : vx * vy ≤ 2 * rb ^ 2)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (ξ η : ℝ) :
    let u1 := |b1|
    let u2 := |b2|
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    let detM := (1 - x1) * (1 - x2) - P
    (0 ≤ b1 * b2 * ξ * η →
      volume (planarRectSet b1 b2 rb vx vy ξ η) ≤
        ENNReal.ofReal (pairCxp u2 vy x1 x2 detM * ξ ^ 2 +
          pairCxp u1 vx x2 x1 detM * η ^ 2 +
          pairCAB x1 x2 P detM * (|ξ| * |η|))) ∧
    (b1 * b2 * ξ * η ≤ 0 →
      volume (planarRectSet b1 b2 rb vx vy ξ η) ≤
        ENNReal.ofReal (pairCxm u2 vy x1 x2 detM * ξ ^ 2 +
          pairCxm u1 vx x2 x1 detM * η ^ 2 +
          pairCAB x1 x2 P detM * (|ξ| * |η|))) := by
  intro u1 u2 x1 x2 P detM
  have ⟨hu1_nn, hu2_nn, hx1_nn, hx2_nn, hP_nn⟩ : 0 ≤ u1 ∧ 0 ≤ u2 ∧ 0 ≤ x1 ∧ 0 ≤ x2 ∧ 0 ≤ P :=
    ⟨abs_nonneg b1, abs_nonneg b2, by positivity, by positivity, by positivity⟩
  have ⟨h1mx1, h1px1, h1mx2, h1px2⟩ : 0 < 1 - x1 ∧ 0 < 1 + x1 ∧ 0 < 1 - x2 ∧ 0 < 1 + x2 :=
    ⟨by linarith only [hx1], by linarith only [hx1_nn], by linarith only [hx2],
      by linarith only [hx2_nn]⟩
  have hP_le_2x : P ≤ 2 * x1 * x2 := by
    have hmul : x1 * x2 * (vx * vy) ≤ x1 * x2 * (2 * rb ^ 2) := by gcongr
    have heq : P * rb ^ 2 = x1 * x2 * (vx * vy) := by
      dsimp only [P, x1, x2]
      ring
    nlinarith only [heq, hmul, sq_pos_of_pos hrb]
  have hdpp_ge_one : 1 ≤ (1 + x1) * (1 + x2) - P := by
    nlinarith only [sq_nonneg (x1 - x2), hx1, hx2, hx1_nn, hx2_nn, hP_le_2x]
  have hdpp_pos : 0 < (1 + x1) * (1 + x2) - P := by linarith only [hdpp_ge_one]
  obtain ⟨hcAB_eq, hcAB_p_le⟩ :=
    pairCAB_bounds hx1_nn hx2_nn h1mx1 h1px1 h1mx2 h1px2 hP_nn hdetM hdpp_pos rfl
  obtain ⟨hsign_p, hsign_m⟩ := volume_planarRectSet_eq_sign b1 b2 rb vx vy ξ η
  rw [← sq_abs ξ, ← sq_abs η]
  refine ⟨fun hp => ?_, fun hm => ?_⟩
  · rw [hsign_p hp]
    obtain ⟨hb1, hb2, hb3, hb4⟩ := quadOut_pos_bounds hu1_nn hu2_nn hvx hvy
      h1mx1 h1px1 h1mx2 h1px2 hdetM hdpp_ge_one rfl rfl rfl rfl
    refine (volume_planarRectSet_le_of_quad_bounds h1px1 h1mx1 h1px2 h1mx2 hdpp_pos (by positivity)
      (by positivity) hdetM (abs_nonneg ξ) (abs_nonneg η) hb1 hb2 hb3 hb4).trans
      (ENNReal.ofReal_le_ofReal ?_)
    calc _ = pairCxp u2 vy x1 x2 detM * |ξ| ^ 2 + pairCxp u1 vx x2 x1 detM * |η| ^ 2 +
          (1 / ((1 + x1) * (1 + x2) - P) + 1 / ((1 + x1) * (1 - x2)) +
            1 / ((1 - x1) * (1 + x2)) + 1 / ((1 - x1) * (1 - x2))) * (|ξ| * |η|) := by
          unfold pairCxp
          ring
      _ ≤ _ := by gcongr
  · rw [hsign_m hm]
    obtain ⟨hb1, hb2, hb3, hb4⟩ := quadOut_neg_bounds hu1_nn hu2_nn hvx hvy hx1_nn hx2_nn
      h1mx1 h1mx2 hdetM hP_le_2x rfl rfl rfl rfl
    refine (volume_planarRectSet_le_of_quad_bounds h1px1 h1mx1
      (by simpa only [neg_mul, ← sub_eq_add_neg] using h1mx2)
      (by simpa only [neg_mul, sub_neg_eq_add] using h1px2)
      (by simpa only [neg_mul, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add] using
        (by positivity : 0 < (1 + x1) * (1 - x2) + P))
      (by simpa only [neg_mul, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using hdpp_pos)
      (by simpa only [neg_mul, mul_neg, ← sub_eq_add_neg] using hdetM)
      (by simpa only [neg_mul, mul_neg, sub_neg_eq_add] using
        (by positivity : 0 < (1 - x1) * (1 + x2) + P))
      (abs_nonneg ξ) (abs_nonneg η) hb1 hb2 hb3 hb4).trans_eq (congrArg ENNReal.ofReal ?_)
    rw [← hcAB_eq]
    unfold pairCxm
    ring

theorem volume_planarRectSet_le_out {b1 b2 rb vx vy : ℝ}
    (hrb : 0 < rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1) (hx2 : |b2| * rb < 1)
    (hvxy : vx * vy ≤ 2 * rb ^ 2)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (ξ η : ℝ) :
    let u1 := |b1|
    let u2 := |b2|
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    let detM := (1 - x1) * (1 - x2) - P
    volume (planarRectSet b1 b2 rb vx vy ξ η) ≤
      ENNReal.ofReal (pairCxMax u2 vy x1 x2 detM * ξ ^ 2 +
        pairCxMax u1 vx x2 x1 detM * η ^ 2 +
        pairCAB x1 x2 P detM * (|ξ| * |η|)) := by
  intro u1 u2 x1 x2 P detM
  obtain ⟨hp, hm⟩ := volume_planarRectSet_le_out_signed hrb hvx hvy hx1 hx2 hvxy hdetM ξ η
  rcases le_total 0 (b1 * b2 * ξ * η) with h | h
  · exact (hp h).trans (ENNReal.ofReal_le_ofReal (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))) le_rfl))
  · exact (hm h).trans (ENNReal.ofReal_le_ofReal (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) le_rfl))

private theorem planarRectSet_tail_le (cxm cAB cxe : ℝ) {cem k A B : ℝ}
    (hcem : 0 ≤ cem) (ht : |B| < k * |A|) :
    cxm * A ^ 2 + cem * B ^ 2 + cAB * (|A| * |B|) ≤
      cxe * (|A| * |B|) + (cxm + max 0 (cAB - cxe) * k + cem * k ^ 2) * A ^ 2 := by
  have hB_sq : cem * B ^ 2 ≤ cem * (k ^ 2 * A ^ 2) := by
    rw [← sq_abs B, ← sq_abs A, ← mul_pow]
    gcongr
  have hdiff : (cAB - cxe) * (|A| * |B|) ≤ max 0 (cAB - cxe) * k * A ^ 2 := calc
    (cAB - cxe) * (|A| * |B|) ≤ max 0 (cAB - cxe) * (|A| * (k * |A|)) := by
      gcongr
      exact le_max_right _ _
    _ = max 0 (cAB - cxe) * k * A ^ 2 := by
      rw [← sq_abs A]
      ring
  linarith only [hB_sq, hdiff]

private theorem one_sub_abs_le_add_sign {e b rb : ℝ} (he : |e| = 1) (hrb : 0 ≤ rb) :
    1 - |b| * rb ≤ 1 + e * b * rb ∧ 1 - |b| * rb ≤ 1 - e * b * rb := by
  have ha : |e * b * rb| = |b| * rb := by simp only [abs_mul, he, one_mul, abs_of_nonneg hrb]
  exact ⟨by linarith only [neg_abs_le (e * b * rb), ha],
    by linarith only [le_abs_self (e * b * rb), ha]⟩

private theorem hd_quad_pos {b1 b2 bb2 rb vx vy e1 e2 : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (h1mx1 : 0 < 1 - |b1| * rb) (h1mx2 : 0 < 1 - |b2| * rb)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (hbb2 : |bb2| = |b2|) :
    0 < (1 + e1 * b1 * rb) * (1 + e2 * bb2 * rb) - (-e2 * b1 * vx) * (-e1 * bb2 * vy) := by
  have he1a : |e1| = 1 := by rcases he1 with rfl | rfl <;> norm_num
  have he2a : |e2| = 1 := by rcases he2 with rfl | rfl <;> norm_num
  have h1 := (one_sub_abs_le_add_sign (b := b1) he1a hrb).1
  have h2 := hbb2 ▸ (one_sub_abs_le_add_sign (b := bb2) he2a hrb).1
  have h3 : (-e2 * b1 * vx) * (-e1 * bb2 * vy) ≤ |b1| * |b2| * vx * vy :=
    (le_abs_self _).trans_eq (by
      simp only [abs_mul, abs_neg, he1a, he2a, hbb2, abs_of_nonneg hvx, abs_of_nonneg hvy]
      ring)
  linarith [mul_le_mul h1 h2 h1mx2.le (by linarith only [h1, h1mx1])]

private theorem quadrantRectSet_reflected_false {detM detM2 u v x B A mp m p q : ℝ}
    (hdetM : 0 < detM) (hdetM2 : 0 < detM2) (hsum : detM2 + u * v = detM)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (hp : 0 ≤ p) (h1mx : 0 ≤ 1 - x)
    (hmp : 1 - x ≤ mp) (hm : m ≤ u)
    (hub : detM * q ≤ (1 - x) * B + v * A)
    (hk : u * (1 - x) * B ≤ detM2 * A) :
    ¬(mp * p - m * q < -A) := by
  intro hn
  have hstep1 : detM2 * (u * (detM * q)) ≤ detM2 * (u * ((1 - x) * B + v * A)) := by gcongr
  have hm_k : detM2 * (u * (1 - x) * B) ≤ detM2 * (detM2 * A) := by gcongr
  have hid : detM2 * (u * ((1 - x) * B + v * A)) - detM2 * (detM * A) =
      detM2 * (u * (1 - x) * B) - detM2 * (detM2 * A) := by
    rw [← hsum]
    ring
  have huq : u * q ≤ A := le_of_mul_le_mul_left
    (show detM2 * detM * (u * q) ≤ detM2 * detM * A by linarith only [hstep1, hm_k, hid])
    (by positivity)
  nlinarith only [hn, huq, h1mx, hmp, hp, hm, hq]

private theorem quadrantRectSet_shoelace_le_and_nonneg
    {b1 b2 bb2 rb vx vy e1 e2 A B : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (h1mx1 : 0 < 1 - |b1| * rb) (h1mx2 : 0 < 1 - |b2| * rb)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (hdetM2 : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - 2 * (|b1| * |b2| * vx * vy))
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (hbb2 : |bb2| = |b2|)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk1 : |b1| * vx * (1 - |b1| * rb) * B ≤
      ((1 - |b1| * rb) * (1 - |b2| * rb) - 2 * (|b1| * |b2| * vx * vy)) * A)
    (hk2 : |b2| * vy * (1 - |b2| * rb) * A ≤
      ((1 - |b1| * rb) * (1 - |b2| * rb) - 2 * (|b1| * |b2| * vx * vy)) * B)
    (hu1B : |b1| * vx * B ≤ (1 - |b2| * rb) * A)
    (hu2A : |b2| * vy * A ≤ (1 - |b1| * rb) * B) :
    let m00 := 1 + e1 * b1 * rb
    let m00p := 1 - e1 * b1 * rb
    let m01 := -e2 * b1 * vx
    let m10 := -e1 * bb2 * vy
    let m11 := 1 + e2 * bb2 * rb
    let m11p := 1 - e2 * bb2 * rb
    volume (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) ≤
      ENNReal.ofReal (A * B / (m00 * m11 - m01 * m10) -
        m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
        m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))) ∧
    0 ≤ A * B / (m00 * m11 - m01 * m10) -
      m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
      m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10)) := by
  intro m00 m00p m01 m10 m11 m11p
  set x1 := |b1| * rb
  set x2 := |b2| * rb
  set u1v := |b1| * vx
  set u2v := |b2| * vy
  set detM := (1 - x1) * (1 - x2) - |b1| * |b2| * vx * vy
  set detM2 := (1 - x1) * (1 - x2) - 2 * (|b1| * |b2| * vx * vy)
  have ⟨he1a, he2a⟩ : |e1| = 1 ∧ |e2| = 1 :=
    ⟨by rcases he1 with rfl | rfl <;> norm_num, by rcases he2 with rfl | rfl <;> norm_num⟩
  obtain ⟨hm00, hm00p⟩ := one_sub_abs_le_add_sign (b := b1) he1a hrb
  obtain ⟨hm11, hm11p⟩ := hbb2 ▸ one_sub_abs_le_add_sign (b := bb2) he2a hrb
  have ⟨hm01_le, hnm01_le⟩ := abs_le.mp (show |m01| ≤ u1v by
    simp only [m01, u1v, abs_mul, abs_neg, he2a, one_mul, abs_of_nonneg hvx, le_rfl]) |>.symm
  have ⟨hm10_le, hnm10_le⟩ := abs_le.mp (show |m10| ≤ u2v by
    simp only [m10, u2v, abs_mul, abs_neg, he1a, one_mul, hbb2, abs_of_nonneg hvy, le_rfl]) |>.symm
  have hdM := hd_quad_pos hrb hvx hvy h1mx1 h1mx2 hdetM he1 he2 hbb2
  have hu_diff : 0 ≤ m11 * A - m01 * B := by nlinarith only [hu1B, hm11, hA, hm01_le, hB]
  have hv_diff : 0 ≤ m00 * B - m10 * A := by nlinarith only [hu2A, hm00, hB, hm10_le, hA]
  have ⟨hm00_pos, hm11_pos⟩ : 0 < m00 ∧ 0 < m11 := ⟨h1mx1.trans_le hm00, h1mx2.trans_le hm11⟩
  have hdet_def : (1 - x1) * (1 - x2) - u1v * u2v = detM :=
    congrArg ((1 - x1) * (1 - x2) - ·)
      ((mul_mul_mul_comm |b1| vx |b2| vy).trans (mul_assoc ..).symm)
  have hdet_sum : detM2 + u1v * u2v = detM := by
    linarith only [hdet_def, show detM2 + (|b1| * |b2| * vx * vy) = detM by ring]
  have hsub : quadrantRectSet m00 m00p m01 m10 m11 m11p A B ⊆
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B} := by
    rintro p ⟨hp1, hp2, h1, h2⟩
    have hb1 : (1 - x1) * p.1 - u1v * p.2 < A := by
      rcases h1 with h1 | h1 <;> nlinarith only [h1, hA, hm00, hm00p, hnm01_le, hm01_le, hp1, hp2]
    have hb2 : -u2v * p.1 + (1 - x2) * p.2 < B := by
      rcases h2 with h2 | h2 <;> nlinarith only [h2, hB, hm11, hm11p, hnm10_le, hm10_le, hp1, hp2]
    exact ⟨hp1, hp2, h1.resolve_right (quadrantRectSet_reflected_false (v := u2v) hdetM hdetM2
        hdet_sum (by positivity) hp2 hp1 h1mx1.le hm00p hm01_le (by
          rw [← hdet_def]
          linarith only [mul_lt_mul_of_pos_left hb2 h1mx1,
            mul_le_mul_of_nonneg_left hb1.le (by positivity : 0 ≤ u2v)]) hk1),
      h2.resolve_right fun hlt => quadrantRectSet_reflected_false (v := u1v) hdetM hdetM2
        (by linarith only [hdet_sum]) (by positivity) hp1 hp2 h1mx2.le hm11p hm10_le (by
          rw [← hdet_def]
          linarith only [mul_lt_mul_of_pos_left hb1 h1mx2,
            mul_le_mul_of_nonneg_left hb2.le (by positivity : 0 ≤ u1v)]) hk2
        (by linarith only [hlt])⟩
  refine ⟨(measure_mono hsub).trans
    (volume_quad_shoelace_le hm00_pos hm11_pos hdM hA hB (by positivity) (by positivity)),
    (show A * B / (m00 * m11 - m01 * m10) - m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
        m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10)) =
      A * (m00 * B - m10 * A) / (2 * m00 * (m00 * m11 - m01 * m10)) +
        B * (m11 * A - m01 * B) / (2 * m11 * (m00 * m11 - m01 * m10)) by
      field_simp [hm00_pos.ne', hm11_pos.ne', hdM.ne']
      ring).symm ▸ by positivity⟩

private theorem one_add_sq_mul_D_nonneg {b rb vx vy : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hx : |b| * rb < 1) :
    0 ≤ 1 + b ^ 2 * (vx * vy - rb ^ 2) := by
  have h1x : 0 < 1 - (|b| * rb) ^ 2 := by nlinarith only [mul_nonneg (abs_nonneg b) hrb, hx]
  rw [show 1 + b ^ 2 * (vx * vy - rb ^ 2) = (1 - (|b| * rb) ^ 2) + b ^ 2 * (vx * vy) by
    rw [mul_pow, sq_abs]
    ring]
  positivity

/-- Positivity of `pairQp` and `pairQm` under the determinant condition. -/
theorem pairQp_pairQm_pos {b1 b2 rb vx vy : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy) :
    0 < pairQp b1 b2 rb (vx * vy - rb ^ 2) ∧ 0 < pairQm b1 b2 rb (vx * vy - rb ^ 2) := by
  have h1mx1 : 0 < 1 - |b1| * rb := by linarith only [hx1]
  have h1mx2 : 0 < 1 - |b2| * rb := pos_of_mul_pos_right
    (by linarith only [hdetM, (by positivity : 0 ≤ |b1| * |b2| * vx * vy)]) h1mx1.le
  have hd (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :=
    hd_quad_pos hrb hvx hvy h1mx1 h1mx2 hdetM he1 he2 rfl
  refine ⟨(show pairQp b1 b2 rb (vx * vy - rb ^ 2) =
        ((1 + b1 * rb) * (1 + b2 * rb) - (-b1 * vx) * (-b2 * vy)) *
        ((1 + b1 * rb) * (1 - b2 * rb) - (b1 * vx) * (-b2 * vy)) by
      unfold pairQp
      ring).symm ▸ mul_pos (by linarith only [hd 1 1 (.inl rfl) (.inl rfl)])
        (by linarith only [hd 1 (-1) (.inl rfl) (.inr rfl)]),
    (show pairQm b1 b2 rb (vx * vy - rb ^ 2) =
        ((1 - b1 * rb) * (1 + b2 * rb) - (-b1 * vx) * (b2 * vy)) *
        ((1 - b1 * rb) * (1 - b2 * rb) - (b1 * vx) * (b2 * vy)) by
      unfold pairQm
      ring).symm ▸ mul_pos (by linarith only [hd (-1) 1 (.inr rfl) (.inl rfl)])
        (by linarith only [hd (-1) (-1) (.inr rfl) (.inr rfl)])⟩

private theorem pair_quadrant_rational_sum_le {b1 b2 bb2 rb vx vy ξ η : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1) (hx2 : |b2| * rb < 1)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (hbb2_abs : |bb2| = |b2|) (hbb2_sq : bb2 ^ 2 = b2 ^ 2) :
    let D := vx * vy - rb ^ 2
    let A := |ξ|
    let B := |η|
    let d11 := (1 + b1 * rb) * (1 + bb2 * rb) - (-b1 * vx) * (-bb2 * vy)
    let d12 := (1 + b1 * rb) * (1 - bb2 * rb) - (b1 * vx) * (-bb2 * vy)
    let d21 := (1 - b1 * rb) * (1 + bb2 * rb) - (-b1 * vx) * (bb2 * vy)
    let d22 := (1 - b1 * rb) * (1 - bb2 * rb) - (b1 * vx) * (bb2 * vy)
    (A * B / d11 - (-bb2 * vy) * A ^ 2 / (2 * (1 + b1 * rb) * d11) -
        (-b1 * vx) * B ^ 2 / (2 * (1 + bb2 * rb) * d11)) +
      (A * B / d12 - (-bb2 * vy) * A ^ 2 / (2 * (1 + b1 * rb) * d12) -
        (b1 * vx) * B ^ 2 / (2 * (1 - bb2 * rb) * d12)) +
      (A * B / d21 - (bb2 * vy) * A ^ 2 / (2 * (1 - b1 * rb) * d21) -
        (-b1 * vx) * B ^ 2 / (2 * (1 + bb2 * rb) * d21)) +
      (A * B / d22 - (bb2 * vy) * A ^ 2 / (2 * (1 - b1 * rb) * d22) -
        (b1 * vx) * B ^ 2 / (2 * (1 - bb2 * rb) * d22)) ≤
      pairAbsCx2 b1 b2 rb vy D * ξ ^ 2 +
        pairAbsCe2 b1 b2 rb vx D * η ^ 2 + pairCxe b1 b2 rb D * (|ξ| * |η|) := by
  intro D A B d11 d12 d21 d22
  have hd_eq {e1 e2 d : ℝ} (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
      (h : (1 + e1 * b1 * rb) * (1 + e2 * bb2 * rb) - (-e2 * b1 * vx) * (-e1 * bb2 * vy) = d) :
      0 < d := h ▸ hd_quad_pos hrb hvx hvy (by linarith only [hx1]) (by linarith only [hx2]) hdetM
    he1 he2 hbb2_abs
  have ⟨hd11, hd12, hd21, hd22⟩ : 0 < d11 ∧ 0 < d12 ∧ 0 < d21 ∧ 0 < d22 :=
    ⟨hd_eq (.inl rfl) (.inl rfl) (by ring), hd_eq (.inl rfl) (.inr rfl) (by ring),
      hd_eq (.inr rfl) (.inl rfl) (by ring), hd_eq (.inr rfl) (.inr rfl) (by ring)⟩
  have hpm {z : ℝ} (hz : |z| * rb < 1) : 0 < 1 + z * rb ∧ 0 < 1 - z * rb :=
    (one_sub_abs_le_add_sign (e := 1) (b := z) (by norm_num) hrb).imp
      (fun h => by linarith only [hz, one_mul z ▸ h])
      (fun h => by linarith only [hz, one_mul z ▸ h])
  obtain ⟨h1pb1, h1mb1⟩ := hpm hx1
  obtain ⟨h1pbb2, h1mbb2⟩ := hpm (hbb2_abs.symm ▸ hx2)
  set Q := pairQp b1 b2 rb D * pairQm b1 b2 rb D
  have ⟨hQp_d, hQm_d⟩ : d11 * d12 = pairQp b1 b2 rb D ∧ d21 * d22 = pairQm b1 b2 rb D := by
    refine ⟨?_, ?_⟩ <;> simp only [pairQp, pairQm, d11, d12, d21, d22, D, ← hbb2_sq] <;> ring
  have hQ_pos : 0 < Q := mul_pos (hQp_d ▸ mul_pos hd11 hd12) (hQm_d ▸ mul_pos hd21 hd22)
  have ⟨hcxe_id, hcx2_id, hce2_id⟩ :
      1 / d11 + 1 / d12 + 1 / d21 + 1 / d22 = pairCxe b1 b2 rb D ∧
      -(-bb2 * vy) / (2 * (1 + b1 * rb) * d11) - (-bb2 * vy) / (2 * (1 + b1 * rb) * d12) -
        (bb2 * vy) / (2 * (1 - b1 * rb) * d21) - (bb2 * vy) / (2 * (1 - b1 * rb) * d22) =
        -4 * b1 * bb2 * rb * vy * (1 + b2 ^ 2 * D) / Q ∧
      -(-b1 * vx) / (2 * (1 + bb2 * rb) * d11) - (b1 * vx) / (2 * (1 - bb2 * rb) * d12) -
        (-b1 * vx) / (2 * (1 + bb2 * rb) * d21) - (b1 * vx) / (2 * (1 - bb2 * rb) * d22) =
        -4 * b1 * bb2 * rb * vx * (1 + b1 ^ 2 * D) / Q := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [pairCxe, Q, ← hQp_d, ← hQm_d, ← hbb2_sq] <;>
      field_simp [h1pb1.ne', h1mb1.ne', h1pbb2.ne', h1mbb2.ne', hd11.ne', hd12.ne',
        hd21.ne', hd22.ne'] <;> dsimp only [d11, d12, d21, d22, D] <;> ring
  refine (le_of_eq (show _ = (-4 * b1 * bb2 * rb * vy * (1 + b2 ^ 2 * D) / Q) * ξ ^ 2 +
      (-4 * b1 * bb2 * rb * vx * (1 + b1 ^ 2 * D) / Q) * η ^ 2 +
      pairCxe b1 b2 rb D * (|ξ| * |η|) by
    rw [← hcxe_id, ← hcx2_id, ← hce2_id, ← sq_abs ξ, ← sq_abs η]
    dsimp only [A, B]
    ring)).trans ?_
  have habs_le {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ 1 + s ^ 2 * D) :
      -4 * b1 * bb2 * rb * v * (1 + s ^ 2 * D) / Q ≤
      4 * |b1| * |b2| * rb * v * (1 + s ^ 2 * D) / Q := div_le_div_of_nonneg_right
    (by nlinarith only [(le_abs_self (-b1 * bb2)).trans_eq (by rw [abs_mul, abs_neg, hbb2_abs]),
      show 0 ≤ rb * v * (1 + s ^ 2 * D) by positivity]) hQ_pos.le
  have hcx2_le : _ ≤ pairAbsCx2 b1 b2 rb vy D :=
    habs_le hvy (one_add_sq_mul_D_nonneg hrb hvx hvy hx2)
  have hce2_le : _ ≤ pairAbsCe2 b1 b2 rb vx D :=
    habs_le hvx (one_add_sq_mul_D_nonneg hrb hvx hvy hx1)
  gcongr

theorem volume_planarRectSet_le_in {b1 b2 rb vx vy : ℝ}
    (hrb : 0 < rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1) (hx2 : |b2| * rb < 1)
    (hvxy : vx * vy ≤ 2 * rb ^ 2)
    (hdetM2 : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - 2 * (|b1| * |b2| * vx * vy))
    (ξ η : ℝ) :
    let D := vx * vy - rb ^ 2
    let u1 := |b1|
    let u2 := |b2|
    let x1 := u1 * rb
    let x2 := u2 * rb
    let P := u1 * u2 * vx * vy
    let detM := (1 - x1) * (1 - x2) - P
    let detM2 := (1 - x1) * (1 - x2) - 2 * P
    let k2 := u2 * vy * (1 - x2) / detM2
    let k1 := u1 * vx * (1 - x1) / detM2
    let cxe := pairCxe b1 b2 rb D
    let cxm := pairCxMax u2 vy x1 x2 detM
    let cem := pairCxMax u1 vx x2 x1 detM
    let cAB := pairCAB x1 x2 P detM
    let tail_cx := cxm + max 0 (cAB - cxe) * k2 + cem * k2 ^ 2
    let tail_ce := cem + max 0 (cAB - cxe) * k1 + cxm * k1 ^ 2
    volume (planarRectSet b1 b2 rb vx vy ξ η) ≤
      ENNReal.ofReal (pairAbsCx2 b1 b2 rb vy D * ξ ^ 2 +
        pairAbsCe2 b1 b2 rb vx D * η ^ 2 + cxe * (|ξ| * |η|) +
        (if |η| < k2 * |ξ| then tail_cx * ξ ^ 2 else 0) +
        (if |ξ| < k1 * |η| then tail_ce * η ^ 2 else 0)) := by
  intro D u1 u2 x1 x2 P detM detM2 k2 k1 cxe cxm cem cAB tail_cx tail_ce
  have hP_nn : 0 ≤ P := by positivity
  have hdetM : 0 < detM := by linarith only [(hdetM2 : 0 < (1 - x1) * (1 - x2) - 2 * P), hP_nn]
  have ⟨h1mx1, h1mx2⟩ : 0 < 1 - x1 ∧ 0 < 1 - x2 := ⟨by linarith only [hx1], by linarith only [hx2]⟩
  have ⟨hx1_abs, hx2_abs⟩ : |x1| < 1 ∧ |x2| < 1 :=
    ⟨(abs_of_nonneg (by positivity)).trans_lt hx1, (abs_of_nonneg (by positivity)).trans_lt hx2⟩
  have hcxm_nn := pairCxMax_nonneg (abs_nonneg b2) hvy hx2_abs hx1_abs.ne hdetM.ne'
  have hcem_nn := pairCxMax_nonneg (abs_nonneg b1) hvx hx1_abs hx2_abs.ne hdetM.ne'
  have hextra : 0 ≤ pairAbsCx2 b1 b2 rb vy D * ξ ^ 2 + pairAbsCe2 b1 b2 rb vx D * η ^ 2 := by
    have ⟨_, _⟩ := pairQp_pairQm_pos hrb.le hvx hvy hx1 hdetM
    have := one_add_sq_mul_D_nonneg hrb.le hvx hvy hx1
    have := one_add_sq_mul_D_nonneg hrb.le hvx hvy hx2
    unfold pairAbsCx2 pairAbsCe2
    positivity
  have hout := volume_planarRectSet_le_out hrb hvx hvy hx1 hx2 hvxy hdetM ξ η
  by_cases ht1 : |η| < k2 * |ξ|
  · refine hout.trans (ENNReal.ofReal_le_ofReal (by
      have : 0 ≤ tail_ce := add_nonneg (add_nonneg hcem_nn
        (mul_nonneg (le_max_left _ _) (by positivity))) (by positivity)
      simp only [ht1, ↓reduceIte]
      linarith only [planarRectSet_tail_le cxm cAB cxe hcem_nn ht1, hextra,
        (by split_ifs <;> positivity : 0 ≤ if |ξ| < k1 * |η| then tail_ce * η ^ 2 else 0)]))
  by_cases ht2 : |ξ| < k1 * |η|
  · refine hout.trans (ENNReal.ofReal_le_ofReal (by
      simp only [ht1, ht2, ↓reduceIte, add_zero]
      linarith only [planarRectSet_tail_le cem cAB cxe hcxm_nn ht2, hextra, mul_comm |η| |ξ|]))
  simp only [ht1, ht2, ↓reduceIte, add_zero]
  obtain ⟨bb2, hbb2_cases, _, hvol_abs⟩ := volume_planarRectSet_abs_xi b1 b2 rb vx vy ξ η
  rw [hvol_abs]
  have ⟨habs_bb2, hbb2_sq⟩ : |bb2| = u2 ∧ bb2 ^ 2 = b2 ^ 2 := by
    rcases hbb2_cases with rfl | rfl <;> simp [u2]
  have hcone {u mx1 mx2 A' B' : ℝ} (hmx1 : 0 < mx1) (hA' : 0 ≤ A')
      (hdet_le : detM2 ≤ mx1 * mx2) (hle : u * mx1 / detM2 * B' ≤ A') :
      u * mx1 * B' ≤ detM2 * A' ∧ u * B' ≤ mx2 * A' :=
    let hk := mul_comm A' detM2 ▸ (div_le_iff₀ hdetM2).mp (by rwa [← div_mul_eq_mul_div])
    ⟨hk, le_of_mul_le_mul_left (by nlinarith only [hk, hdet_le, hA']) hmx1⟩
  obtain ⟨hk1, hu1B⟩ := hcone (mx2 := 1 - x2) h1mx1 (abs_nonneg ξ) (by linarith only [hP_nn])
    (by simpa only [k1] using not_lt.mp ht2)
  obtain ⟨hk2, hu2A⟩ := hcone (mx2 := 1 - x1) h1mx2 (abs_nonneg η) (by linarith only [hP_nn])
    (by simpa only [k2] using not_lt.mp ht1)
  have hq (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :=
    quadrantRectSet_shoelace_le_and_nonneg hrb.le hvx hvy h1mx1 h1mx2 hdetM hdetM2 he1 he2
      habs_bb2 (abs_nonneg ξ) (abs_nonneg η) hk1 hk2 hu1B hu2A
  obtain ⟨⟨h1, hn1⟩, ⟨h2, hn2⟩, ⟨h3, hn3⟩, ⟨h4, hn4⟩⟩ :=
    (⟨hq 1 1 (.inl rfl) (.inl rfl), hq 1 (-1) (.inl rfl) (.inr rfl),
      hq (-1) 1 (.inr rfl) (.inl rfl), hq (-1) (-1) (.inr rfl) (.inr rfl)⟩ : _ ∧ _ ∧ _ ∧ _)
  simp only [one_mul, neg_one_mul, neg_neg, show ∀ x y : ℝ, 1 + -x * y = 1 - x * y from
      fun _ _ => by ring, show ∀ x y : ℝ, 1 - -x * y = 1 + x * y from fun _ _ => by ring]
    at h1 h2 h3 h4 hn1 hn2 hn3 hn4
  refine (volume_planarRectSet_le_sum_quadrants b1 bb2 rb vx vy |ξ| |η|).trans
    ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_)
  rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (by positivity) hn3,
    ← ENNReal.ofReal_add (by positivity) hn4]
  exact ENNReal.ofReal_le_ofReal
    (pair_quadrant_rational_sum_le hrb.le hvx hvy hx1 hx2 hdetM habs_bb2 hbb2_sq)

end Cslib.Circuits.Frontier.Gaussian.PairBound
