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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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
  let S : Set (ℝ × ℝ) := {p | U₀ ≤ p.1 ∧ p.1 < U₁ ∧
    α₀ + β₀ * p.1 ≤ p.2 ∧ p.2 < α₁ + β₁ * p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        ((measurableSet_le (by fun_prop) measurable_snd).inter
          (measurableSet_lt measurable_snd (by fun_prop))))
  rw [Measure.volume_eq_prod, Measure.prod_apply hSm]
  let g : ℝ → ℝ := (Ico U₀ U₁).indicator fun u => (α₁ - α₀) + (β₁ - β₀) * u
  have hg_le (u : ℝ) : volume (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal (g u) := by
    dsimp only [g]
    by_cases hu : u ∈ Ico U₀ U₁
    · have hsub : Prod.mk u ⁻¹' S = Ico (α₀ + β₀ * u) (α₁ + β₁ * u) :=
        Set.ext fun v => by simp [S, hu.1, hu.2]
      rw [hsub, Real.volume_Ico, indicator_of_mem hu]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hemp : Prod.mk u ⁻¹' S = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ h => hu ⟨h.1, h.2.1⟩
      rw [hemp, measure_empty, indicator_of_notMem hu, ENNReal.ofReal_zero]
  have hg_nn : ∀ u, 0 ≤ g u := fun u =>
    Set.indicator_nonneg (fun u hu => by linarith [hlin u hu.1 hu.2]) u
  have hcont : Continuous fun u : ℝ => (α₁ - α₀) + (β₁ - β₀) * u := by fun_prop
  have hg_int : Integrable g :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (hcont.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self)
  refine (lintegral_mono hg_le).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  dsimp only [g]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hU]
  have hd : ∀ x ∈ uIcc U₀ U₁,
      HasDerivAt (fun y => (α₁ - α₀) * y + (β₁ - β₀) / 2 * y ^ 2)
        ((α₁ - α₀) + (β₁ - β₀) * x) x := fun x _ => by
    refine (((hasDerivAt_id x).const_mul (α₁ - α₀)).add
      ((hasDerivAt_pow 2 x).const_mul ((β₁ - β₀) / 2))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable U₀ U₁)]
  ring

private theorem volume_preimage_swap (S : Set (ℝ × ℝ)) :
    volume (Prod.swap ⁻¹' S) = volume S := by
  rw [Measure.volume_eq_prod, Measure.measurePreserving_swap.measure_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding, ← Measure.volume_eq_prod]

private theorem volume_between_linear_swap_le {V₀ V₁ α₀ β₀ α₁ β₁ : ℝ} (hV : V₀ ≤ V₁)
    (hlin : ∀ v, V₀ ≤ v → v < V₁ → α₀ + β₀ * v ≤ α₁ + β₁ * v) :
    volume {p : ℝ × ℝ | V₀ ≤ p.2 ∧ p.2 < V₁ ∧
        α₀ + β₀ * p.2 ≤ p.1 ∧ p.1 < α₁ + β₁ * p.2} ≤
      ENNReal.ofReal ((α₁ - α₀) * (V₁ - V₀) + (β₁ - β₀) / 2 * (V₁ ^ 2 - V₀ ^ 2)) := by
  have hpre : {p : ℝ × ℝ | V₀ ≤ p.2 ∧ p.2 < V₁ ∧
        α₀ + β₀ * p.2 ≤ p.1 ∧ p.1 < α₁ + β₁ * p.2} =
      Prod.swap ⁻¹' {q : ℝ × ℝ | V₀ ≤ q.1 ∧ q.1 < V₁ ∧
        α₀ + β₀ * q.1 ≤ q.2 ∧ q.2 < α₁ + β₁ * q.1} := rfl
  rw [hpre, volume_preimage_swap]
  exact volume_between_linear_le hV hlin

private theorem volume_origin_triangle_le {m00 m01 A u_star v_star : ℝ}
    (hm00 : 0 < m00) (hA_nn : 0 ≤ A) (hv_nn : 0 ≤ v_star) (huv : 0 < v_star ∨ 0 < u_star)
    (hA : m00 * u_star + m01 * v_star = A) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        u_star * p.2 ≤ v_star * p.1 ∧ m00 * p.1 + m01 * p.2 < A} ≤
      ENNReal.ofReal (A * v_star / (2 * m00)) := by
  rcases eq_or_lt_of_le hv_nn with rfl | hv_pos
  · have hu_pos : 0 < u_star := huv.resolve_left (lt_irrefl 0)
    have hsub : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
          u_star * p.2 ≤ 0 * p.1 ∧ m00 * p.1 + m01 * p.2 < A} ⊆ univ ×ˢ ({0} : Set ℝ) := by
      rintro p ⟨_, hp2, hdiag, _⟩
      exact ⟨trivial,
        le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [hdiag]) hu_pos) hp2⟩
    refine (measure_mono hsub).trans ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact bot_le
  rcases eq_or_lt_of_le hA_nn with rfl | hA_pos
  · have hemp : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        u_star * p.2 ≤ v_star * p.1 ∧ m00 * p.1 + m01 * p.2 < 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p ⟨_, hp2, hdiag, hlt⟩ => by
        nlinarith only [mul_le_mul_of_nonneg_left hdiag hm00.le,
          mul_neg_of_pos_of_neg hv_pos hlt, hA, hp2]
    rw [hemp, measure_empty]
    exact bot_le
  · have hsub : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
        u_star * p.2 ≤ v_star * p.1 ∧ m00 * p.1 + m01 * p.2 < A} ⊆
        {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 < v_star ∧
          0 + u_star / v_star * p.2 ≤ p.1 ∧ p.1 < A / m00 + (-m01 / m00) * p.2} := by
      rintro p ⟨_, hp2, hdiag, hlt⟩
      have h3 : (m00 * u_star + m01 * v_star) * p.2 < A * v_star := by
        linarith only [mul_le_mul_of_nonneg_left hdiag hm00.le, mul_lt_mul_of_pos_left hlt hv_pos]
      refine ⟨hp2, lt_of_mul_lt_mul_left (hA ▸ h3) hA_pos.le, ?_, ?_⟩
      · rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ hv_pos]
        linarith only [hdiag]
      · rw [show A / m00 + -m01 / m00 * p.2 = (A - m01 * p.2) / m00 by ring, lt_div_iff₀ hm00]
        linarith only [hlt]
    refine (measure_mono hsub).trans ((volume_between_linear_swap_le hv_pos.le ?_).trans_eq ?_)
    · intro v _ hv1
      have hid : A / m00 + -m01 / m00 * v - (0 + u_star / v_star * v) =
          A * (v_star - v) / (m00 * v_star) := by
        rw [← hA]
        field_simp [hm00.ne', hv_pos.ne']
        ring
      exact sub_nonneg.mp (hid ▸ div_nonneg (mul_nonneg hA_pos.le (sub_nonneg.mpr hv1.le))
        (by positivity))
    · congr 1
      rw [← hA]
      field_simp [hm00.ne', hv_pos.ne']
      ring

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
  have hcram1 : m00 * u_s + m01 * v_s = A := by
    dsimp only [u_s, v_s]; field_simp [hdM.ne']; dsimp only [dM]; ring
  have hcram2 : m11 * v_s + m10 * u_s = B := by
    dsimp only [u_s, v_s]; field_simp [hdM.ne']; dsimp only [dM]; ring
  have hshoelace : A * v_s / (2 * m00) + B * u_s / (2 * m11) =
      A * B / dM - m10 * A ^ 2 / (2 * m00 * dM) - m01 * B ^ 2 / (2 * m11 * dM) := by
    dsimp only [u_s, v_s]; field_simp [hm00.ne', hm11.ne', hdM.ne']; ring
  let M : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B}
  change volume M ≤ _
  by_cases h0 : u_s = 0 ∧ v_s = 0
  · have hA0 : A = 0 := by rw [← hcram1, h0.1, h0.2]; ring
    have hB0 : B = 0 := by rw [← hcram2, h0.1, h0.2]; ring
    have hemp : M = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hp1, hp2, h1, h2⟩ => by
      rw [hA0] at h1
      rw [hB0] at h2
      rcases le_or_gt 0 m01 with hm01 | hm01
      · nlinarith only [hm00, hp1, hp2, hm01, h1]
      · nlinarith only [hdM, hp1, (show (m00 * m11 - m01 * m10) * p.1 < 0 by
          nlinarith only [hm11, hm01, h1, h2])]
    rw [hemp, measure_empty]
    exact bot_le
  · have huv : 0 < v_s ∨ 0 < u_s :=
      hv_nn.eq_or_lt.symm.imp id fun hv0 =>
        lt_of_le_of_ne hu_nn fun hu0 => h0 ⟨hu0.symm, hv0.symm⟩
    let T₁ : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      u_s * p.2 ≤ v_s * p.1 ∧ m00 * p.1 + m01 * p.2 < A}
    let T₂ : Set (ℝ × ℝ) := Prod.swap ⁻¹' {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
      v_s * q.2 ≤ u_s * q.1 ∧ m11 * q.1 + m10 * q.2 < B}
    have hsub : M ⊆ T₁ ∪ T₂ := fun p ⟨hp1, hp2, h1, h2⟩ => by
      rcases le_total (u_s * p.2) (v_s * p.1) with hle | hle
      · exact Or.inl ⟨hp1, hp2, hle, h1⟩
      · exact Or.inr ⟨hp2, hp1, hle, by change m11 * p.2 + m10 * p.1 < B; linarith only [h2]⟩
    have hvT₁ := volume_origin_triangle_le hm00 hA hv_nn huv hcram1
    have hvT₂ : volume T₂ ≤ ENNReal.ofReal (B * u_s / (2 * m11)) := by
      rw [volume_preimage_swap]
      exact volume_origin_triangle_le hm11 hB hu_nn huv.symm hcram2
    rw [← hshoelace, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (measure_mono hsub).trans ((measure_union_le T₁ T₂).trans (add_le_add hvT₁ hvT₂))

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
  refine ⟨?_, by unfold mixedOutTerm; split_ifs <;> positivity⟩
  unfold mixedOutTerm
  by_cases hc : 0 < c
  · simp only [hc, ↓reduceIte]
    have triangle {U : ℝ} (hU : 0 ≤ U) (hcut : ∀ p ∈ mixedRegion a b c d A B, p.1 < U) :
        volume (mixedRegion a b c d A B) ≤ ENNReal.ofReal (c / d * U ^ 2 / 2) := by
      have hsub : mixedRegion a b c d A B ⊆ {p | 0 ≤ p.1 ∧ p.1 < U ∧
          0 + 0 * p.1 ≤ p.2 ∧ p.2 < 0 + (c / d) * p.1} := by
        intro p hp
        have hpU := hcut p hp
        obtain ⟨hp1, hp2, _, h2⟩ := hp
        refine ⟨hp1, hpU, by linarith, ?_⟩
        rw [zero_add, div_mul_eq_mul_div, lt_div_iff₀ hd]
        linarith
      refine (measure_mono hsub).trans ((volume_between_linear_le hU ?_).trans_eq ?_)
      · intro u hu _
        simp only [zero_mul, add_zero, zero_add]
        positivity
      · congr 1
        ring
    by_cases hb : 0 ≤ b
    · simp only [hb, ↓reduceIte]
      refine (triangle (U := A / a) (by positivity) ?_).trans_eq ?_
      · rintro p ⟨_, hp2, h1, _⟩
        exact (lt_div_iff₀ ha).mpr (by nlinarith only [hb, hp2, h1])
      · congr 1
        field_simp [ha.ne', hd.ne']
    · simp only [hb, ↓reduceIte]
      refine (triangle (U := d * A / (a * d + b * c)) (by positivity) ?_).trans_eq ?_
      · rintro p ⟨_, _, h1, h2⟩
        exact (lt_div_iff₀ hdet).mpr (by nlinarith only [hd, h1, h2, hB, not_le.mp hb])
      · congr 1
        field_simp [hd.ne', hdet.ne']
  · simp only [hc, ↓reduceIte]
    have hemp : mixedRegion a b c d A B = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun p ⟨hp1, hp2, _, h2⟩ => by
        nlinarith only [hd, hB, hp1, hp2, h2, not_lt.mp hc]
    rw [hemp, measure_empty, ENNReal.ofReal_zero]

private theorem volume_quad_half_triangle_le {a b c d A B : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hb : 0 ≤ b) (hc : c < 0) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ a * p.1 + b * p.2 < A ∧ c * p.1 + d * p.2 < B} ≤
      ENNReal.ofReal (A * B / (a * d) + (-c) * A ^ 2 / (2 * d * a ^ 2)) := by
  refine (measure_mono (t := {p | 0 ≤ p.1 ∧ p.1 < A / a ∧ 0 + 0 * p.1 ≤ p.2 ∧
      p.2 < B / d + (-c / d) * p.1}) (by
    rintro p ⟨hp1, hp2, h1, h2⟩
    refine ⟨hp1, (lt_div_iff₀ ha).mpr (by nlinarith only [hb, hp2, h1]), by linarith, ?_⟩
    rw [show B / d + -c / d * p.1 = (B - c * p.1) / d by ring, lt_div_iff₀ hd]
    linarith)).trans ((volume_between_linear_le (by positivity) fun u hu0 _ => by
    have : 0 ≤ -c := by linarith
    simp only [zero_mul, add_zero]
    positivity).trans_eq ?_)
  congr 1
  field_simp [ha.ne', hd.ne']
  ring

private theorem volume_quadrantRectSet_le_out {m00 m00p : ℝ} (m01 m10 : ℝ) {m11 m11p A B : ℝ}
    (hm00 : 0 < m00) (hm00p : 0 < m00p) (hm11 : 0 < m11) (hm11p : 0 < m11p)
    (hdM : 0 < m00 * m11 - m01 * m10)
    (hdN2 : 0 < m00 * m11p + m01 * m10) (hdN1 : 0 < m00p * m11 + m01 * m10)
    (hdNN : 0 < m00p * m11p - m01 * m10) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    volume (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) ≤
      ENNReal.ofReal (quadOutTerm m00 m00p m01 m10 m11 m11p A B) ∧
    0 ≤ quadOutTerm m00 m00p m01 m10 m11 m11p A B := by
  let MM : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B}
  let MN := mixedRegion m00 m01 m10 m11p A B
  let NM := Prod.swap ⁻¹' mixedRegion m11 m10 m01 m00p B A
  have hcover : quadrantRectSet m00 m00p m01 m10 m11 m11p A B ⊆ (MM ∪ MN) ∪ NM := by
    rintro p ⟨hp1, hp2, h1 | h1, h2 | h2⟩
    · exact Or.inl (Or.inl ⟨hp1, hp2, h1, h2⟩)
    · exact Or.inl (Or.inr ⟨hp1, hp2, h1, h2⟩)
    · exact Or.inr ⟨hp2, hp1, by change m11 * p.2 + m10 * p.1 < B; linarith,
        by change -m01 * p.2 + m00p * p.1 < -A; linarith⟩
    · exfalso
      have hp10 : 0 < m01 := by
        by_contra hc
        nlinarith only [hm00p, hp1, hp2, hA, not_lt.mp hc, h1]
      nlinarith only [hdNN, hm11p, hp10, hp1, hA, hB,
        (show (m00p * m11p - m01 * m10) * p.1 + m11p * A + m01 * B < 0 by
          nlinarith only [hm11p, hp10, h1, h2])]
  have ⟨hvMM, hnn1⟩ : volume MM ≤ ENNReal.ofReal (quadMMTerm m00 m01 m10 m11 A B) ∧
      0 ≤ quadMMTerm m00 m01 m10 m11 A B := by
    unfold quadMMTerm
    rcases le_or_gt 0 m01 with hm01 | hm01 <;> rcases le_or_gt 0 m10 with hm10 | hm10
    · simp only [hm01, hm10, and_self, ↓reduceIte]
      refine ⟨(measure_mono (t := {p | 0 ≤ p.1 ∧ p.1 < A / m00 ∧ 0 + 0 * p.1 ≤ p.2 ∧
            p.2 < B / m11 + 0 * p.1}) (by
          rintro p ⟨hp1, hp2, h1, h2⟩
          refine ⟨hp1, (lt_div_iff₀ hm00).mpr (by nlinarith only [hm01, hp2, h1]), by linarith, ?_⟩
          rw [zero_mul, add_zero, lt_div_iff₀ hm11]
          nlinarith only [hm10, hp1, h2])).trans
        ((volume_between_linear_le (by positivity) fun _ _ _ => by
          simp only [zero_mul, add_zero]
          positivity).trans_eq (by congr 1; ring)), by positivity⟩
    · simp only [hm01, not_le.mpr hm10, hm10, and_self, and_false, ↓reduceIte]
      have : 0 ≤ -m10 := by linarith
      exact ⟨volume_quad_half_triangle_le hm00 hm11 hm01 hm10 hA hB, by positivity⟩
    · simp only [not_le.mpr hm01, hm01, hm10, and_self, false_and, ↓reduceIte]
      have : 0 ≤ -m01 := by linarith
      have hswap : MM = Prod.swap ⁻¹' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧
          m11 * q.1 + m10 * q.2 < B ∧ m01 * q.1 + m00 * q.2 < A} :=
        Set.ext fun ⟨x, y⟩ => by
          simp only [MM, mem_ofPred_eq, mem_preimage, Prod.fst_swap, Prod.snd_swap,
            add_comm (m11 * y), add_comm (m01 * y)]
          tauto
      rw [hswap, volume_preimage_swap]
      exact ⟨(volume_quad_half_triangle_le hm11 hm00 hm10 hm01 hB hA).trans_eq (by congr 1; ring),
        by positivity⟩
    · simp only [not_le.mpr hm01, not_le.mpr hm10, false_and, and_false, ↓reduceIte]
      have : 0 ≤ -m01 := by linarith
      have : 0 ≤ -m10 := by linarith
      exact ⟨(volume_quad_shoelace_le hm00 hm11 hdM hA hB
        (div_nonneg (by nlinarith only [hm11, hA, hm01, hB]) hdM.le)
        (div_nonneg (by nlinarith only [hm00, hB, hm10, hA]) hdM.le)).trans_eq
        (by congr 1; ring), by positivity⟩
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
  rcases abs_lt.mp hy with ⟨hy0, hy1⟩
  have h1my : 0 < 1 - y := by linarith only [hy1]
  have h1py : 0 < 1 + y := by linarith only [hy0]
  unfold pairCxMax
  by_cases hxm1 : -1 < x
  · refine le_trans ?_ (le_max_left _ _)
    unfold pairCxp
    have : 0 < 1 + x := by linarith only [hxm1]
    positivity
  · have hxm : x < -1 := lt_of_le_of_ne (not_lt.mp hxm1) (fun h => hx (by simp [h]))
    have h1mx : 0 < 1 - x := by linarith only [hxm]
    by_cases hd0 : 0 < d
    · refine le_trans ?_ (le_max_right _ _)
      unfold pairCxm
      positivity
    · have hd_neg : d < 0 := lt_of_le_of_ne (not_lt.mp hd0) hd
      by_cases hd2 : d ≤ -2
      · refine le_trans ?_ (le_max_right _ _)
        have hpair : 0 ≤ 1 / (1 + y) + 1 / ((1 - x) * d) := by
          have hle : 1 / ((1 - x) * (-d)) ≤ 1 / (1 + y) :=
            one_div_le_one_div_of_le h1py (by nlinarith only [hy1, hxm, hd2])
          rw [mul_neg, div_neg] at hle
          linarith
        unfold pairCxm
        rw [add_assoc]
        positivity
      · refine le_trans ?_ (le_max_left _ _)
        have h1px : 1 + x ≠ 0 := by linarith only [hxm]
        have hsq : 0 ≤ (1 / (1 + x) + (1 - y) / (-d)) ^ 2 / (1 - y) := by positivity
        have hexp : (1 / (1 + x) + (1 - y) / (-d)) ^ 2 / (1 - y) =
            1 / ((1 + x) ^ 2 * (1 - y)) + (1 - y) / d ^ 2 + 2 / (-d) * (1 / (1 + x)) := by
          field_simp [h1px, h1my.ne', hd]
          ring
        have hle_c : 2 / (-d) * (1 / (1 + x)) ≤ 1 / (1 + x) := by
          have : 1 ≤ 2 / (-d) :=
            (one_le_div (by linarith only [hd_neg])).mpr (by linarith only [hd2])
          have : 1 / (1 + x) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith only [hxm])
          nlinarith
        have h3 : 0 ≤ 1 / ((1 + x) ^ 2 * (1 - y)) + (1 - y) / d ^ 2 + 1 / (1 + x) := by
          linarith only [hsq, hexp, hle_c]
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
      volume (planarRectSet (-b1) (-b2) rb vx vy ξ η) := by
  have hpre : planarRectSet b1 b2 rb vx vy ξ η =
      (Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) ⁻¹'
        planarRectSet (-b1) (-b2) rb vx vy ξ η := by
    ext ⟨x, y⟩
    simp only [planarRectSet, mem_ofPred_eq, mem_preimage, Prod.map_apply, abs_neg]
    ring_nf
  rw [hpre, volume_preimage_neg_neg (measurableSet_planarRectSet _ _ _ _ _ _ _)]

private theorem volume_planarRectSet_neg_xi (b1 b2 rb vx vy ξ η : ℝ) :
    volume (planarRectSet b1 b2 rb vx vy ξ η) =
      volume (planarRectSet b1 b2 rb vx vy (-ξ) (-η)) := by
  have hpre : planarRectSet b1 b2 rb vx vy ξ η =
      (Prod.map (@Neg.neg ℝ _) (@Neg.neg ℝ _)) ⁻¹'
        planarRectSet b1 b2 rb vx vy (-ξ) (-η) := by
    ext ⟨x, y⟩
    simp only [planarRectSet, mem_ofPred_eq, mem_preimage, Prod.map_apply, abs_neg]
    rw [← abs_neg (ξ - _ + _), ← abs_neg (η + _ - _)]
    ring_nf
  rw [hpre, volume_preimage_neg_neg (measurableSet_planarRectSet _ _ _ _ _ _ _)]

private theorem planarRectSet_neg_eta (b1 b2 rb vx vy ξ η : ℝ) :
    planarRectSet b1 b2 rb vx vy ξ η = planarRectSet b1 (-b2) rb vx vy ξ (-η) := by
  ext ⟨x, y⟩
  simp only [planarRectSet, mem_ofPred_eq]
  rw [← abs_neg (η + _ - _)]
  ring_nf

private theorem volume_planarRectSet_abs_xi (b1 b2 rb vx vy ξ η : ℝ) :
    ∃ bb2 : ℝ, (bb2 = b2 ∨ bb2 = -b2) ∧
      bb2 * |ξ| * |η| = b2 * ξ * η ∧
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet b1 bb2 rb vx vy |ξ| |η|) := by
  rcases le_or_gt 0 ξ with hξ | hξ <;> rcases le_or_gt 0 η with hη | hη
  · exact ⟨b2, Or.inl rfl, by rw [abs_of_nonneg hξ, abs_of_nonneg hη],
      by rw [abs_of_nonneg hξ, abs_of_nonneg hη]⟩
  · exact ⟨-b2, Or.inr rfl, by rw [abs_of_nonneg hξ, abs_of_neg hη]; ring,
      by rw [abs_of_nonneg hξ, abs_of_neg hη, planarRectSet_neg_eta]⟩
  · refine ⟨-b2, Or.inr rfl, by rw [abs_of_neg hξ, abs_of_nonneg hη]; ring, ?_⟩
    rw [abs_of_neg hξ, abs_of_nonneg hη, volume_planarRectSet_neg_xi, planarRectSet_neg_eta,
      neg_neg]
  · exact ⟨b2, Or.inl rfl, by rw [abs_of_neg hξ, abs_of_neg hη]; ring,
      by rw [abs_of_neg hξ, abs_of_neg hη, volume_planarRectSet_neg_xi]⟩

private theorem volume_planarRectSet_eq_sign (b1 b2 rb vx vy ξ η : ℝ) :
    (0 ≤ b1 * b2 * ξ * η →
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet |b1| |b2| rb vx vy |ξ| |η|)) ∧
    (b1 * b2 * ξ * η ≤ 0 →
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet |b1| (-|b2|) rb vx vy |ξ| |η|)) := by
  have hb : ∃ c2, |c2| = |b2| ∧ |b1| * c2 = b1 * b2 ∧
      volume (planarRectSet b1 b2 rb vx vy ξ η) =
        volume (planarRectSet |b1| c2 rb vx vy ξ η) := by
    rcases le_or_gt 0 b1 with hb1 | hb1
    · exact ⟨b2, rfl, by rw [abs_of_nonneg hb1], by rw [abs_of_nonneg hb1]⟩
    · exact ⟨-b2, abs_neg b2, by rw [abs_of_neg hb1]; ring,
        by rw [abs_of_neg hb1]; exact volume_planarRectSet_neg_b b1 b2 rb vx vy ξ η⟩
  obtain ⟨c2, hc2_abs, hprod_b, hv_b⟩ := hb
  obtain ⟨c2', hc2'_cases, hprod_z, hv_z⟩ := volume_planarRectSet_abs_xi |b1| c2 rb vx vy ξ η
  have hc2'_abs : |c2'| = |b2| := by
    rcases hc2'_cases with rfl | rfl <;> simp [hc2_abs]
  have hprod_all : |b1| * |ξ| * |η| * c2' = b1 * b2 * ξ * η := by
    rw [show |b1| * |ξ| * |η| * c2' = |b1| * (c2' * |ξ| * |η|) by ring, hprod_z,
      show |b1| * (c2 * ξ * η) = (|b1| * c2) * ξ * η by ring, hprod_b]
  have hflip_zero (h0 : |b1| * |ξ| * |η| = 0) :
      volume (planarRectSet |b1| c2' rb vx vy |ξ| |η|) =
        volume (planarRectSet |b1| (-c2') rb vx vy |ξ| |η|) := by
    rcases mul_eq_zero.mp h0 with h12 | hη0
    · rcases mul_eq_zero.mp h12 with hb0 | hξ0
      · rw [hb0]
        simpa using volume_planarRectSet_neg_b 0 c2' rb vx vy |ξ| |η|
      · rw [hξ0, volume_planarRectSet_neg_xi, planarRectSet_neg_eta, neg_zero, neg_neg]
    · rw [hη0, planarRectSet_neg_eta, neg_zero]
  have hnn : 0 ≤ |b1| * |ξ| * |η| := by positivity
  rw [hv_b, hv_z, ← hc2'_abs, ← hprod_all]
  refine ⟨fun hp => ?_, fun hm => ?_⟩
  · rcases le_or_gt 0 c2' with hc | hc
    · rw [abs_of_nonneg hc]
    · rw [abs_of_neg hc, hflip_zero (by nlinarith only [hnn, hp, hc])]
  · rcases le_or_gt c2' 0 with hc | hc
    · rw [abs_of_nonpos hc, neg_neg]
    · rw [abs_of_pos hc, hflip_zero (by nlinarith only [hnn, hm, hc])]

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
  have habs_eq {s z : ℝ} (hs : s = 1 ∨ s = -1) (hz : 0 ≤ s * z) : |z| = s * z := by
    rcases hs with rfl | rfl
    · exact (abs_of_nonneg (by linarith only [hz])).trans (one_mul z).symm
    · exact (abs_of_nonpos (by linarith only [hz])).trans (neg_one_mul z).symm
  have hmem {s1 s2 x y : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
      (hx0 : 0 ≤ s1 * x) (hy0 : 0 ≤ s2 * y) (h : (x, y) ∈ planarRectSet b1 bb2 rb vx vy A B) :
      f s1 s2 (x, y) ∈ Q s1 s2 := by
    have hx := lt_abs.mp (habs_eq hs1 hx0 ▸ h.1)
    have hy := lt_abs.mp (habs_eq hs2 hy0 ▸ h.2)
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
      exact ⟨hx0, hy0, hx.imp (fun h => by dsimp [f]; linarith) (fun h => by dsimp [f]; linarith),
        hy.imp (fun h => by dsimp [f]; linarith) (fun h => by dsimp [f]; linarith)⟩
  have hcover : planarRectSet b1 bb2 rb vx vy A B ⊆
      ((f 1 1 ⁻¹' Q 1 1 ∪ f 1 (-1) ⁻¹' Q 1 (-1)) ∪ f (-1) 1 ⁻¹' Q (-1) 1) ∪
        f (-1) (-1) ⁻¹' Q (-1) (-1) := by
    rintro ⟨x, y⟩ hxy
    rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
    · exact Or.inl (Or.inl (Or.inl (hmem (.inl rfl) (.inl rfl) (by linarith) (by linarith) hxy)))
    · exact Or.inl (Or.inl (Or.inr (hmem (.inl rfl) (.inr rfl) (by linarith) (by linarith) hxy)))
    · exact Or.inl (Or.inr (hmem (.inr rfl) (.inl rfl) (by linarith) (by linarith) hxy))
    · exact Or.inr (hmem (.inr rfl) (.inr rfl) (by linarith) (by linarith) hxy)
  have hmp_sign {s : ℝ} (hs : s = 1 ∨ s = -1) : MeasurePreserving (s * ·) volume volume := by
    rcases hs with rfl | rfl
    · exact (funext one_mul : (fun x : ℝ => (1 : ℝ) * x) = id) ▸ MeasurePreserving.id volume
    · simpa only [neg_one_mul] using Measure.measurePreserving_neg volume
  have hpre {s1 s2 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) :
      volume (f s1 s2 ⁻¹' Q s1 s2) = volume (Q s1 s2) :=
    (Measure.volume_eq_prod (α := ℝ) (β := ℝ) ▸ (hmp_sign hs1).prod (hmp_sign hs2)).measure_preimage
      (measurableSet_quadrantRectSet _ _ _ _ _ _ _ _).nullMeasurableSet
  refine (measure_mono hcover).trans (((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)).trans_eq ?_)
  rw [hpre (.inl rfl) (.inl rfl), hpre (.inl rfl) (.inr rfl),
    hpre (.inr rfl) (.inl rfl), hpre (.inr rfl) (.inr rfl)]
  simp only [Q, one_mul, neg_one_mul, neg_neg,
    show ∀ x y : ℝ, 1 + -x * y = 1 - x * y from fun _ _ => by ring,
    show ∀ x y : ℝ, 1 - -x * y = 1 + x * y from fun _ _ => by ring]

private theorem quadOutTerm_swap (m00 m00p m01 m10 m11 m11p A B : ℝ) :
    quadOutTerm m00 m00p m01 m10 m11 m11p A B =
      quadOutTerm m11 m11p m10 m01 m00 m00p B A := by
  unfold quadOutTerm quadMMTerm
  rcases le_or_gt 0 m01 with h01 | h01 <;> rcases le_or_gt 0 m10 with h10 | h10
  · simp only [h01, h10, and_self, ↓reduceIte]; ring
  · simp only [h01, h10, not_le.mpr h10, and_true, and_false, false_and, ↓reduceIte]; ring
  · simp only [h01, h10, not_le.mpr h01, and_true, and_false, false_and, ↓reduceIte]; ring
  · simp only [not_le.mpr h01, not_le.mpr h10, false_and, and_false, ↓reduceIte]; ring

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
  have hm01_nn : 0 ≤ -m01 := neg_nonneg.mpr hm01
  have hm10_nn : 0 ≤ -m10 := neg_nonneg.mpr hm10
  have hd_le_prod : D ≤ m00 * m11 := by nlinarith only [hD_le, hm01, hm10]
  have hdiv {c a d X : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hle : D ≤ d) :
      c * X ^ 2 / (2 * a * d) ≤ c / 2 * (1 / (a * D)) * X ^ 2 := by
    rw [show c * X ^ 2 / (2 * a * d) = c / 2 * (1 / (a * d)) * X ^ 2 by ring]
    gcongr
  split_ifs with hc1 hc2 hc3
  · rw [le_antisymm hm01 hc1.1, le_antisymm hm10 hc1.2]
    simp
  · rw [le_antisymm hm01 hc2.1]
    simp only [zero_mul, sub_zero, neg_zero, zero_div, add_zero]
    linarith only [hdiv (X := A) hm10_nn hm00 hd_le_prod,
      show (-m10) * A ^ 2 / (2 * m11 * m00 ^ 2) = (-m10) * A ^ 2 / (2 * m00 * (m00 * m11)) by ring]
  · rw [le_antisymm hm10 hc3.2]
    simp only [mul_zero, sub_zero, neg_zero, zero_div, zero_mul, add_zero]
    linarith only [hdiv (d := m11 * m00) (X := B) hm01_nn hm11 (by linarith only [hd_le_prod]),
      show (-m01) * B ^ 2 / (2 * m00 * m11 ^ 2) = (-m01) * B ^ 2 / (2 * m11 * (m11 * m00)) by ring]
  · linarith only [hdiv (X := A) hm10_nn hm00 hD_le, hdiv (X := B) hm01_nn hm11 hD_le]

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
  have hnu1v_np : -u1 * vx ≤ 0 := by linarith only [hu1v_nn]
  have hnu2v_np : -u2 * vy ≤ 0 := by linarith only [hu2v_nn]
  have hP_nn : 0 ≤ P := by rw [← hP_def]; positivity
  have hdet_le : detM ≤ (1 - x1) * (1 - x2) := by linarith only [hdet_def, hP_nn]
  have hdet_pm : detM = (1 - x1) * (1 - x2) + u1 * vx * (-u2 * vy) := by
    rw [← hdet_def, ← hP_def]; ring
  have hdet_mp : detM = (1 - x2) * (1 - x1) + u2 * vy * (-u1 * vx) := by
    rw [← hdet_def, ← hP_def]; ring
  have hP_mm : -u1 * vx * (-u2 * vy) = P := by rw [← hP_def]; ring
  rw [hx1_def, hx2_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (quadOutTerm_le_of_nonpos_nonpos h1px1 h1px2 hnu1v_np hnu2v_np one_pos
      (hP_mm.symm ▸ hdpp_ge_one)).trans_eq ?_
    rw [hP_mm]; ring
  · exact (quadOutTerm_le_of_nonneg_nonpos h1mx1 hu1v_nn hnu2v_np hdetM
      hdet_pm.le hdet_le).trans_eq (by ring)
  · rw [quadOutTerm_swap]
    exact (quadOutTerm_le_of_nonneg_nonpos h1mx2 hu2v_nn hnu1v_np hdetM
      hdet_mp.le (by linarith only [hdet_le])).trans_eq (by ring)
  · exact (quadOutTerm_le_of_nonneg_nonneg hu1v_nn hu2v_nn).trans_eq (by ring)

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
  have hnu1v_np : -u1 * vx ≤ 0 := by linarith only [hu1v_nn]
  have hnu2v_np : (-u2) * vy ≤ 0 := by linarith only [hu2v_nn]
  have hnx2_add : 1 + -u2 * rb = 1 - x2 := by rw [← hx2_def]; ring
  have hnx2_sub : 1 - -u2 * rb = 1 + x2 := by rw [← hx2_def]; ring
  have hneg_nu2v : -(-u2) * vy = u2 * vy := by ring
  have hdet_eq : (1 - x1) * (1 - x2) - -u1 * vx * ((-u2) * vy) = detM := by
    rw [← hdet_def, ← hP_def]; ring
  have hdiag {a b c d X Y : ℝ} (h1ma : 0 < 1 - a) (h1pa : 0 < 1 + a)
      (hb_nn : 0 ≤ b) (hc : 0 ≤ c) (hd : d ≤ 0) (hcd : c * d = -P) (hP2 : P ≤ 2 * a * b) :
      quadOutTerm (1 - a) (1 + a) c d (1 + b) (1 - b) X Y ≤
        X * Y / ((1 - a) * (1 + b)) + (-d) / 2 * (1 / ((1 - a) ^ 2 * (1 + b))) * X ^ 2 +
          c / 2 * (1 / (1 + a)) * Y ^ 2 := by
    have hD1 : 1 + a ≤ (1 + a) * (1 + b) + c * d := by
      rw [hcd]; nlinarith only [hP2, hb_nn, h1ma]
    have hD2 : 1 + a ≤ (1 + a) * (1 + b) := by nlinarith only [hb_nn, h1pa]
    refine (quadOutTerm_le_of_nonneg_nonpos h1pa hc hd h1pa hD1 hD2).trans_eq ?_
    have heq : (1 + a) / (1 + a) ^ 2 = 1 / (1 + a) := by field_simp [h1pa.ne']
    rw [heq]; ring
  rw [hx1_def, hnx2_add, hnx2_sub, hneg_nu2v]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quadOutTerm_swap]
    refine (hdiag h1mx2 (by linarith only [hx2_nn]) hx1_nn hu2v_nn hnu1v_np
      (by rw [← hP_def]; ring) (by linarith only [hP_le_2x])).trans_eq (by ring)
  · exact (quadOutTerm_le_of_nonneg_nonneg hu1v_nn hu2v_nn).trans_eq (by ring)
  · refine (quadOutTerm_le_of_nonpos_nonpos h1mx1 h1mx2 hnu1v_np hnu2v_np hdetM hdet_eq.ge).trans_eq
      ?_
    rw [hdet_eq]; ring
  · refine (hdiag h1mx1 (by linarith only [hx1_nn]) hx2_nn hu1v_nn hnu2v_np
      (by rw [← hP_def]; ring) hP_le_2x).trans_eq (by ring)

private theorem pairCAB_bounds {x1 x2 P detM : ℝ}
    (hx1_nn : 0 ≤ x1) (hx2_nn : 0 ≤ x2) (h1mx1 : 0 < 1 - x1) (h1px1 : 0 < 1 + x1)
    (h1mx2 : 0 < 1 - x2) (h1px2 : 0 < 1 + x2) (hP_nn : 0 ≤ P) (hdetM : 0 < detM)
    (hdpp_pos : 0 < (1 + x1) * (1 + x2) - P) (hdet_def : (1 - x1) * (1 - x2) - P = detM) :
    1 / ((1 + x1) * (1 + x2)) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / detM = pairCAB x1 x2 P detM ∧
    1 / ((1 + x1) * (1 + x2) - P) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / ((1 - x1) * (1 - x2)) ≤ pairCAB x1 x2 P detM := by
  have h1mx1_sq : 0 < 1 - x1 ^ 2 := by nlinarith only [hx1_nn, h1mx1]
  have h1mx2_sq : 0 < 1 - x2 ^ 2 := by nlinarith only [hx2_nn, h1mx2]
  have hcAB_eq : 1 / ((1 + x1) * (1 + x2)) + 1 / ((1 + x1) * (1 - x2)) +
      1 / ((1 - x1) * (1 + x2)) + 1 / detM = pairCAB x1 x2 P detM := by
    unfold pairCAB
    field_simp [h1px1.ne', h1mx1.ne', h1px2.ne', h1mx2.ne', h1mx1_sq.ne', h1mx2_sq.ne', hdetM.ne']
    rw [← hdet_def]; ring
  refine ⟨hcAB_eq, ?_⟩
  rw [← hcAB_eq]
  set a := (1 - x1) * (1 - x2)
  set b := (1 + x1) * (1 + x2)
  have ha : 0 < a := mul_pos h1mx1 h1mx2
  have hb : 0 < b := mul_pos h1px1 h1px2
  have hab : a ≤ b := by dsimp only [a, b]; nlinarith only [hx1_nn, hx2_nn]
  have hdiff : 1 / (b - P) - 1 / b ≤ 1 / detM - 1 / a := by
    rw [show 1 / (b - P) - 1 / b = P / (b * (b - P)) by field_simp [hb.ne', hdpp_pos.ne']; ring,
      show 1 / detM - 1 / a = P / (a * detM) by
        field_simp [ha.ne', hdetM.ne']
        rw [← hdet_def]
        ring]
    gcongr
    linarith only [hab, hdet_def]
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
  have hp1 : -b1 * vx * (-b2 * vy) = b1 * b2 * vx * vy := by ring
  have hp2 : b1 * vx * (-b2 * vy) = -(b1 * b2 * vx * vy) := by ring
  have hp3 : -b1 * vx * (b2 * vy) = -(b1 * b2 * vx * vy) := by ring
  have hp4 : b1 * vx * (b2 * vy) = b1 * b2 * vx * vy := by ring
  refine (volume_planarRectSet_le_sum_quadrants b1 b2 rb vx vy A B).trans ?_
  obtain ⟨h1, hnn1⟩ := volume_quadrantRectSet_le_out (-b1 * vx) (-b2 * vy) h1pb1 h1mb1 h1pb2 h1mb2
    (by linarith only [hd1, hp1]) (by linarith only [hd2, hp1])
    (by linarith only [hd3, hp1]) (by linarith only [hd4, hp1]) hA hB
  obtain ⟨h2, hnn2⟩ := volume_quadrantRectSet_le_out (b1 * vx) (-b2 * vy) h1pb1 h1mb1 h1mb2 h1pb2
    (by linarith only [hd2, hp2]) (by linarith only [hd1, hp2])
    (by linarith only [hd4, hp2]) (by linarith only [hd3, hp2]) hA hB
  obtain ⟨h3, hnn3⟩ := volume_quadrantRectSet_le_out (-b1 * vx) (b2 * vy) h1mb1 h1pb1 h1pb2 h1mb2
    (by linarith only [hd3, hp3]) (by linarith only [hd4, hp3])
    (by linarith only [hd1, hp3]) (by linarith only [hd2, hp3]) hA hB
  obtain ⟨h4, hnn4⟩ := volume_quadrantRectSet_le_out (b1 * vx) (b2 * vy) h1mb1 h1pb1 h1mb2 h1pb2
    (by linarith only [hd4, hp4]) (by linarith only [hd3, hp4])
    (by linarith only [hd2, hp4]) (by linarith only [hd1, hp4]) hA hB
  have hn1 := hnn1.trans hq1
  have hn2 := hnn2.trans hq2
  have hn3 := hnn3.trans hq3
  have hn4 := hnn4.trans hq4
  rw [ENNReal.ofReal_add (by positivity) hn4, ENNReal.ofReal_add (by positivity) hn3,
    ENNReal.ofReal_add hn1 hn2]
  have h1' := h1.trans (ENNReal.ofReal_le_ofReal hq1)
  have h2' := h2.trans (ENNReal.ofReal_le_ofReal hq2)
  have h3' := h3.trans (ENNReal.ofReal_le_ofReal hq3)
  have h4' := h4.trans (ENNReal.ofReal_le_ofReal hq4)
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
  have hu1_nn : 0 ≤ u1 := abs_nonneg b1
  have hu2_nn : 0 ≤ u2 := abs_nonneg b2
  have hx1_nn : 0 ≤ x1 := by positivity
  have hx2_nn : 0 ≤ x2 := by positivity
  have hP_nn : 0 ≤ P := by positivity
  have h1mx1 : 0 < 1 - x1 := by linarith only [hx1]
  have h1px1 : 0 < 1 + x1 := by linarith only [hx1_nn]
  have h1mx2 : 0 < 1 - x2 := by linarith only [hx2]
  have h1px2 : 0 < 1 + x2 := by linarith only [hx2_nn]
  have hP_le_2x : P ≤ 2 * x1 * x2 := by
    have : P * rb ^ 2 = x1 * x2 * (vx * vy) := by dsimp only [P, x1, x2]; ring
    have hmul : x1 * x2 * (vx * vy) ≤ x1 * x2 * (2 * rb ^ 2) := by gcongr
    nlinarith only [this, hmul, sq_pos_of_pos hrb]
  have hdpp_ge_one : 1 ≤ (1 + x1) * (1 + x2) - P := by
    have h2 : 2 * x1 * x2 ≤ x1 + x2 := by
      nlinarith only [sq_nonneg (x1 - x2), hx1, hx2, hx1_nn, hx2_nn]
    nlinarith only [h2, hP_le_2x, hx1_nn, hx2_nn]
  have hdpp_pos : 0 < (1 + x1) * (1 + x2) - P := by linarith only [hdpp_ge_one]
  have hdpm_pos : 0 < (1 + x1) * (1 - x2) + P := by positivity
  have hdmp_pos : 0 < (1 - x1) * (1 + x2) + P := by positivity
  obtain ⟨hcAB_eq, hcAB_p_le⟩ :=
    pairCAB_bounds hx1_nn hx2_nn h1mx1 h1px1 h1mx2 h1px2 hP_nn hdetM hdpp_pos rfl
  obtain ⟨hsign_p, hsign_m⟩ := volume_planarRectSet_eq_sign b1 b2 rb vx vy ξ η
  have hA : 0 ≤ |ξ| := abs_nonneg ξ
  have hB : 0 ≤ |η| := abs_nonneg η
  rw [← sq_abs ξ, ← sq_abs η]
  refine ⟨fun hp => ?_, fun hm => ?_⟩
  · rw [hsign_p hp]
    obtain ⟨hb1, hb2, hb3, hb4⟩ := quadOut_pos_bounds hu1_nn hu2_nn hvx hvy
      h1mx1 h1px1 h1mx2 h1px2 hdetM hdpp_ge_one rfl rfl rfl rfl
    refine (volume_planarRectSet_le_of_quad_bounds h1px1 h1mx1 h1px2 h1mx2
      hdpp_pos hdpm_pos hdmp_pos hdetM hA hB hb1 hb2 hb3 hb4).trans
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
      (by simpa only [neg_mul, mul_neg, ← sub_eq_add_neg, sub_neg_eq_add] using hdpm_pos)
      (by simpa only [neg_mul, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using hdpp_pos)
      (by simpa only [neg_mul, mul_neg, ← sub_eq_add_neg] using hdetM)
      (by simpa only [neg_mul, mul_neg, sub_neg_eq_add] using hdmp_pos)
      hA hB hb1 hb2 hb3 hb4).trans_eq (congrArg ENNReal.ofReal ?_)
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
  · refine (hp h).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold pairCxMax
    gcongr <;> [exact le_max_left _ _; exact le_max_left _ _]
  · refine (hm h).trans (ENNReal.ofReal_le_ofReal ?_)
    unfold pairCxMax
    gcongr <;> [exact le_max_right _ _; exact le_max_right _ _]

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

private theorem hd_quad_pos {b1 b2 bb2 rb vx vy e1 e2 : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (h1mx1 : 0 < 1 - |b1| * rb) (h1mx2 : 0 < 1 - |b2| * rb)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy)
    (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (hbb2 : |bb2| = |b2|) :
    0 < (1 + e1 * b1 * rb) * (1 + e2 * bb2 * rb) - (-e2 * b1 * vx) * (-e1 * bb2 * vy) := by
  have he1a : |e1| = 1 := by rcases he1 with rfl | rfl <;> norm_num
  have he2a : |e2| = 1 := by rcases he2 with rfl | rfl <;> norm_num
  have h1 : 1 - |b1| * rb ≤ 1 + e1 * b1 * rb := by
    have ha : |e1 * b1 * rb| = |b1| * rb := by
      simp only [abs_mul, he1a, one_mul, abs_of_nonneg hrb]
    linarith [neg_abs_le (e1 * b1 * rb), ha]
  have h2 : 1 - |b2| * rb ≤ 1 + e2 * bb2 * rb := by
    have ha : |e2 * bb2 * rb| = |b2| * rb := by
      simp only [abs_mul, he2a, one_mul, hbb2, abs_of_nonneg hrb]
    linarith [neg_abs_le (e2 * bb2 * rb), ha]
  have h3 : (-e2 * b1 * vx) * (-e1 * bb2 * vy) ≤ |b1| * |b2| * vx * vy := by
    have ha : |(-e2 * b1 * vx) * (-e1 * bb2 * vy)| = |b1| * |b2| * vx * vy := by
      simp only [abs_mul, abs_neg, he1a, he2a, hbb2, abs_of_nonneg hvx, abs_of_nonneg hvy]
      ring
    exact (le_abs_self _).trans_eq ha
  have hmul := mul_le_mul h1 h2 h1mx2.le (by linarith only [h1, h1mx1])
  linarith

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
    {x1 x2 u1v u2v detM detM2 m00 m00p m01 m10 m11 m11p A B : ℝ}
    (h1mx1 : 0 < 1 - x1) (h1mx2 : 0 < 1 - x2) (hdetM : 0 < detM) (hdetM2 : 0 < detM2)
    (hdet_def : (1 - x1) * (1 - x2) - u1v * u2v = detM)
    (hdet_sum : detM2 + u1v * u2v = detM)
    (hu1v : 0 ≤ u1v) (hu2v : 0 ≤ u2v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hm00 : 1 - x1 ≤ m00) (hm00p : 1 - x1 ≤ m00p)
    (hm11 : 1 - x2 ≤ m11) (hm11p : 1 - x2 ≤ m11p)
    (hm01 : |m01| ≤ u1v) (hm10 : |m10| ≤ u2v)
    (hdM : 0 < m00 * m11 - m01 * m10)
    (hk1 : u1v * (1 - x1) * B ≤ detM2 * A) (hk2 : u2v * (1 - x2) * A ≤ detM2 * B)
    (hu1B : u1v * B ≤ (1 - x2) * A) (hu2A : u2v * A ≤ (1 - x1) * B) :
    volume (quadrantRectSet m00 m00p m01 m10 m11 m11p A B) ≤
      ENNReal.ofReal (A * B / (m00 * m11 - m01 * m10) -
        m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
        m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10))) ∧
    0 ≤ A * B / (m00 * m11 - m01 * m10) -
      m10 * A ^ 2 / (2 * m00 * (m00 * m11 - m01 * m10)) -
      m01 * B ^ 2 / (2 * m11 * (m00 * m11 - m01 * m10)) := by
  have hm01_le : m01 ≤ u1v := (le_abs_self m01).trans hm01
  have hnm01_le : -m01 ≤ u1v := (neg_le_abs m01).trans hm01
  have hm10_le : m10 ≤ u2v := (le_abs_self m10).trans hm10
  have hnm10_le : -m10 ≤ u2v := (neg_le_abs m10).trans hm10
  have hu_diff : 0 ≤ m11 * A - m01 * B := by nlinarith only [hu1B, hm11, hA, hm01_le, hB]
  have hv_diff : 0 ≤ m00 * B - m10 * A := by nlinarith only [hu2A, hm00, hB, hm10_le, hA]
  have hm00_pos : 0 < m00 := lt_of_lt_of_le h1mx1 hm00
  have hm11_pos : 0 < m11 := lt_of_lt_of_le h1mx2 hm11
  have hsub : quadrantRectSet m00 m00p m01 m10 m11 m11p A B ⊆
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ m00 * p.1 + m01 * p.2 < A ∧ m10 * p.1 + m11 * p.2 < B} := by
    rintro p ⟨hp1, hp2, h1, h2⟩
    have hb1_unif : (1 - x1) * p.1 - u1v * p.2 < A := by
      rcases h1 with h1 | h1 <;> nlinarith only [h1, hA, hm00, hm00p, hnm01_le, hm01_le, hp1, hp2]
    have hb2_unif : -u2v * p.1 + (1 - x2) * p.2 < B := by
      rcases h2 with h2 | h2 <;> nlinarith only [h2, hB, hm11, hm11p, hnm10_le, hm10_le, hp1, hp2]
    have hp2_ub : detM * p.2 < (1 - x1) * B + u2v * A := by
      have hid : (1 - x1) * (-u2v * p.1 + (1 - x2) * p.2) +
          u2v * ((1 - x1) * p.1 - u1v * p.2) = detM * p.2 := by rw [← hdet_def]; ring
      linarith only [mul_lt_mul_of_pos_left hb2_unif h1mx1,
        mul_le_mul_of_nonneg_left hb1_unif.le hu2v, hid]
    have hp1_ub : detM * p.1 < (1 - x2) * A + u1v * B := by
      have hid : (1 - x2) * ((1 - x1) * p.1 - u1v * p.2) +
          u1v * (-u2v * p.1 + (1 - x2) * p.2) = detM * p.1 := by rw [← hdet_def]; ring
      linarith only [mul_lt_mul_of_pos_left hb1_unif h1mx2,
        mul_le_mul_of_nonneg_left hb2_unif.le hu1v, hid]
    have hN1_false : ¬(m00p * p.1 - m01 * p.2 < -A) :=
      quadrantRectSet_reflected_false hdetM hdetM2 hdet_sum hu1v hp2 hp1 h1mx1.le hm00p hm01_le
        hp2_ub.le hk1
    have hN2_false : ¬(-m10 * p.1 + m11p * p.2 < -B) := by
      have h := quadrantRectSet_reflected_false hdetM hdetM2 (by linarith only [hdet_sum])
        hu2v hp1 hp2 h1mx2.le hm11p hm10_le hp1_ub.le hk2
      intro hlt
      exact h (by linarith only [hlt])
    exact ⟨hp1, hp2, h1.resolve_right hN1_false, h2.resolve_right hN2_false⟩
  refine ⟨(measure_mono hsub).trans (volume_quad_shoelace_le hm00_pos hm11_pos hdM hA hB
    (by positivity) (by positivity)), ?_⟩
  set dM := m00 * m11 - m01 * m10
  have hid : A * B / dM - m10 * A ^ 2 / (2 * m00 * dM) - m01 * B ^ 2 / (2 * m11 * dM) =
      A * (m00 * B - m10 * A) / (2 * m00 * dM) + B * (m11 * A - m01 * B) / (2 * m11 * dM) := by
    field_simp [hm00_pos.ne', hm11_pos.ne', hdM.ne']
    ring
  rw [hid]
  positivity

private theorem one_add_sq_mul_D_nonneg {b rb vx vy : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hx : |b| * rb < 1) :
    0 ≤ 1 + b ^ 2 * (vx * vy - rb ^ 2) := by
  have h1x : 0 < 1 - (|b| * rb) ^ 2 := by
    have : 0 ≤ |b| * rb := mul_nonneg (abs_nonneg b) hrb
    nlinarith only [this, hx]
  have : 1 + b ^ 2 * (vx * vy - rb ^ 2) = (1 - (|b| * rb) ^ 2) + b ^ 2 * (vx * vy) := by
    rw [mul_pow, sq_abs]; ring
  rw [this]; positivity

/-- Positivity of `pairQp` and `pairQm` under the determinant condition. -/
theorem pairQp_pairQm_pos {b1 b2 rb vx vy : ℝ}
    (hrb : 0 ≤ rb) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy)
    (hx1 : |b1| * rb < 1)
    (hdetM : 0 < (1 - |b1| * rb) * (1 - |b2| * rb) - |b1| * |b2| * vx * vy) :
    0 < pairQp b1 b2 rb (vx * vy - rb ^ 2) ∧ 0 < pairQm b1 b2 rb (vx * vy - rb ^ 2) := by
  have h1mx1 : 0 < 1 - |b1| * rb := by linarith only [hx1]
  have hP : 0 ≤ |b1| * |b2| * vx * vy := by positivity
  have h1mx2 : 0 < 1 - |b2| * rb :=
    pos_of_mul_pos_right (by linarith only [hdetM, hP]) h1mx1.le
  have hd (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) :=
    hd_quad_pos hrb hvx hvy h1mx1 h1mx2 hdetM he1 he2 rfl
  have hQp_eq : pairQp b1 b2 rb (vx * vy - rb ^ 2) =
      ((1 + b1 * rb) * (1 + b2 * rb) - (-b1 * vx) * (-b2 * vy)) *
      ((1 + b1 * rb) * (1 - b2 * rb) - (b1 * vx) * (-b2 * vy)) := by
    unfold pairQp; ring
  have hQm_eq : pairQm b1 b2 rb (vx * vy - rb ^ 2) =
      ((1 - b1 * rb) * (1 + b2 * rb) - (-b1 * vx) * (b2 * vy)) *
      ((1 - b1 * rb) * (1 - b2 * rb) - (b1 * vx) * (b2 * vy)) := by
    unfold pairQm; ring
  refine ⟨?_, ?_⟩
  · rw [hQp_eq]
    exact mul_pos (by have h := hd 1 1 (Or.inl rfl) (Or.inl rfl); linarith)
      (by have h := hd 1 (-1) (Or.inl rfl) (Or.inr rfl); linarith)
  · rw [hQm_eq]
    exact mul_pos (by have h := hd (-1) 1 (Or.inr rfl) (Or.inl rfl); linarith)
      (by have h := hd (-1) (-1) (Or.inr rfl) (Or.inr rfl); linarith)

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
  have h1mx1 : 0 < 1 - |b1| * rb := by linarith only [hx1]
  have h1mx2 : 0 < 1 - |b2| * rb := by linarith only [hx2]
  have hd_eq {e1 e2 d : ℝ} (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
      (h : (1 + e1 * b1 * rb) * (1 + e2 * bb2 * rb) - (-e2 * b1 * vx) * (-e1 * bb2 * vy) = d) :
      0 < d :=
    h ▸ hd_quad_pos hrb hvx hvy h1mx1 h1mx2 hdetM he1 he2 hbb2_abs
  have hd11 : 0 < d11 := hd_eq (.inl rfl) (.inl rfl) (by dsimp only [d11]; ring)
  have hd12 : 0 < d12 := hd_eq (.inl rfl) (.inr rfl) (by dsimp only [d12]; ring)
  have hd21 : 0 < d21 := hd_eq (.inr rfl) (.inl rfl) (by dsimp only [d21]; ring)
  have hd22 : 0 < d22 := hd_eq (.inr rfl) (.inr rfl) (by dsimp only [d22]; ring)
  have hpm {z : ℝ} (hz : |z| * rb < 1) : 0 < 1 + z * rb ∧ 0 < 1 - z * rb := by
    have : |z * rb| = |z| * rb := by rw [abs_mul, abs_of_nonneg hrb]
    exact ⟨by linarith [neg_abs_le (z * rb)], by linarith [le_abs_self (z * rb)]⟩
  obtain ⟨h1pb1, h1mb1⟩ := hpm hx1
  obtain ⟨h1pbb2, h1mbb2⟩ := hpm (hbb2_abs.symm ▸ hx2)
  have hQp_d : d11 * d12 = pairQp b1 b2 rb D := by
    unfold pairQp
    dsimp only [d11, d12, D]
    rw [← hbb2_sq]
    ring
  have hQm_d : d21 * d22 = pairQm b1 b2 rb D := by
    unfold pairQm
    dsimp only [d21, d22, D]
    rw [← hbb2_sq]
    ring
  have hQp_pos : 0 < pairQp b1 b2 rb D := hQp_d ▸ mul_pos hd11 hd12
  have hQm_pos : 0 < pairQm b1 b2 rb D := hQm_d ▸ mul_pos hd21 hd22
  set cxeS := 1 / d11 + 1 / d12 + 1 / d21 + 1 / d22
  set cx2S := -(-bb2 * vy) / (2 * (1 + b1 * rb) * d11) -
    (-bb2 * vy) / (2 * (1 + b1 * rb) * d12) -
    (bb2 * vy) / (2 * (1 - b1 * rb) * d21) - (bb2 * vy) / (2 * (1 - b1 * rb) * d22)
  set ce2S := -(-b1 * vx) / (2 * (1 + bb2 * rb) * d11) -
    (b1 * vx) / (2 * (1 - bb2 * rb) * d12) -
    (-b1 * vx) / (2 * (1 + bb2 * rb) * d21) - (b1 * vx) / (2 * (1 - bb2 * rb) * d22)
  have h_cxe_id : cxeS = pairCxe b1 b2 rb D := by
    unfold pairCxe
    rw [← hQp_d, ← hQm_d]
    dsimp only [cxeS]
    field_simp [hd11.ne', hd12.ne', hd21.ne', hd22.ne']
    dsimp only [d11, d12, d21, d22]
    ring
  have h_cx2_id : cx2S = -4 * b1 * bb2 * rb * vy * (1 + b2 ^ 2 * D) /
      (pairQp b1 b2 rb D * pairQm b1 b2 rb D) := by
    rw [← hQp_d, ← hQm_d, ← hbb2_sq]
    dsimp only [cx2S]
    field_simp [h1pb1.ne', h1mb1.ne', hd11.ne', hd12.ne', hd21.ne', hd22.ne']
    dsimp only [d11, d12, d21, d22, D]
    ring
  have h_ce2_id : ce2S = -4 * b1 * bb2 * rb * vx * (1 + b1 ^ 2 * D) /
      (pairQp b1 b2 rb D * pairQm b1 b2 rb D) := by
    rw [← hQp_d, ← hQm_d]
    dsimp only [ce2S]
    field_simp [h1pbb2.ne', h1mbb2.ne', hd11.ne', hd12.ne', hd21.ne', hd22.ne']
    dsimp only [d11, d12, d21, d22, D]
    ring
  have hb1bb2_le : -b1 * bb2 ≤ |b1| * |b2| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, abs_neg, hbb2_abs])
  have habs_le {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ 1 + s ^ 2 * D) :
      -4 * b1 * bb2 * rb * v * (1 + s ^ 2 * D) / (pairQp b1 b2 rb D * pairQm b1 b2 rb D) ≤
      4 * |b1| * |b2| * rb * v * (1 + s ^ 2 * D) / (pairQp b1 b2 rb D * pairQm b1 b2 rb D) :=
    div_le_div_of_nonneg_right
      (by nlinarith only [hb1bb2_le, show 0 ≤ rb * v * (1 + s ^ 2 * D) by positivity])
      (by positivity)
  calc _ = cx2S * ξ ^ 2 + ce2S * η ^ 2 + cxeS * (|ξ| * |η|) := by
        rw [← sq_abs ξ, ← sq_abs η]
        dsimp only [cxeS, cx2S, ce2S, A, B]
        ring
    _ ≤ _ := by
      rw [h_cxe_id, h_cx2_id, h_ce2_id]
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
  have hdetM : 0 < detM := by
    dsimp only [detM]
    change 0 < (1 - x1) * (1 - x2) - 2 * P at hdetM2
    linarith only [hdetM2, hP_nn]
  have h1mx1 : 0 < 1 - x1 := by linarith only [hx1]
  have h1mx2 : 0 < 1 - x2 := by linarith only [hx2]
  have hk1_nn : 0 ≤ k1 := by positivity
  have hx1_abs : |x1| < 1 := by rwa [abs_of_nonneg (by positivity : 0 ≤ x1)]
  have hx2_abs : |x2| < 1 := by rwa [abs_of_nonneg (by positivity : 0 ≤ x2)]
  have hcxm_nn : 0 ≤ cxm := pairCxMax_nonneg (abs_nonneg b2) hvy hx2_abs hx1_abs.ne hdetM.ne'
  have hcem_nn : 0 ≤ cem := pairCxMax_nonneg (abs_nonneg b1) hvx hx1_abs hx2_abs.ne hdetM.ne'
  obtain ⟨hQp_pos, hQm_pos⟩ := pairQp_pairQm_pos hrb.le hvx hvy hx1 hdetM
  have hextra : 0 ≤ pairAbsCx2 b1 b2 rb vy D * ξ ^ 2 + pairAbsCe2 b1 b2 rb vx D * η ^ 2 := by
    unfold pairAbsCx2 pairAbsCe2
    have := one_add_sq_mul_D_nonneg hrb.le hvx hvy hx1
    have := one_add_sq_mul_D_nonneg hrb.le hvx hvy hx2
    positivity
  by_cases ht1 : |η| < k2 * |ξ|
  · refine (volume_planarRectSet_le_out hrb hvx hvy hx1 hx2 hvxy hdetM ξ η).trans
      (ENNReal.ofReal_le_ofReal ?_)
    change cxm * ξ ^ 2 + cem * η ^ 2 + cAB * (|ξ| * |η|) ≤ _
    simp only [ht1, ↓reduceIte]
    have ht2_nn : 0 ≤ if |ξ| < k1 * |η| then tail_ce * η ^ 2 else 0 := by
      split_ifs
      · dsimp only [tail_ce]
        have : 0 ≤ max 0 (cAB - cxe) := le_max_left _ _
        positivity
      · rfl
    linarith only [planarRectSet_tail_le cxm cAB cxe hcem_nn ht1, ht2_nn, hextra]
  · by_cases ht2 : |ξ| < k1 * |η|
    · refine (volume_planarRectSet_le_out hrb hvx hvy hx1 hx2 hvxy hdetM ξ η).trans
        (ENNReal.ofReal_le_ofReal ?_)
      change cxm * ξ ^ 2 + cem * η ^ 2 + cAB * (|ξ| * |η|) ≤ _
      simp only [ht1, ht2, ↓reduceIte, add_zero]
      have htail := planarRectSet_tail_le cem cAB cxe hcxm_nn ht2
      rw [mul_comm |η| |ξ|] at htail
      linarith only [htail, hextra]
    · simp only [ht1, ht2, ↓reduceIte, add_zero]
      obtain ⟨bb2, hbb2_cases, _, hvol_abs⟩ := volume_planarRectSet_abs_xi b1 b2 rb vx vy ξ η
      rw [hvol_abs]
      have habs_bb2 : |bb2| = u2 := by rcases hbb2_cases with rfl | rfl <;> simp [u2]
      have hbb2_sq : bb2 ^ 2 = b2 ^ 2 := by rcases hbb2_cases with rfl | rfl <;> ring
      have hdet_def_uv : (1 - x1) * (1 - x2) - u1 * vx * (u2 * vy) = detM := by
        dsimp only [detM, P]
        ring
      have hdet_sum_uv : detM2 + u1 * vx * (u2 * vy) = detM := by
        dsimp only [detM, detM2, P]
        ring
      have hdet_le_prod : detM2 ≤ (1 - x1) * (1 - x2) := by
        dsimp only [detM2]
        linarith only [hP_nn]
      have hcone_cross {u mx1 mx2 A' B' : ℝ} (hmx1 : 0 < mx1) (hA' : 0 ≤ A')
          (hdet_le : detM2 ≤ mx1 * mx2) (hle : u * mx1 / detM2 * B' ≤ A') :
          u * mx1 * B' ≤ detM2 * A' ∧ u * B' ≤ mx2 * A' := by
        have hk : u * mx1 * B' ≤ detM2 * A' :=
          mul_comm A' detM2 ▸ (div_le_iff₀ hdetM2).mp (by rwa [← div_mul_eq_mul_div])
        exact ⟨hk, le_of_mul_le_mul_left
          (by nlinarith only [hk, hdet_le, hA']) hmx1⟩
      obtain ⟨hk1_ineq, hu1B_le⟩ := hcone_cross (mx2 := 1 - x2) h1mx1 (abs_nonneg ξ)
        hdet_le_prod (by simpa only [k1] using not_lt.mp ht2)
      obtain ⟨hk2_ineq, hu2A_le⟩ := hcone_cross (mx2 := 1 - x1) h1mx2 (abs_nonneg η)
        (by linarith only [hdet_le_prod]) (by simpa only [k2] using not_lt.mp ht1)
      have hpm {e b x : ℝ} (he : |e| = 1) (hb : |b| * rb = x) :
          1 - x ≤ 1 + e * b * rb ∧ 1 - x ≤ 1 - e * b * rb := by
        have ha : |e * b * rb| = x := by simp only [abs_mul, he, one_mul, abs_of_pos hrb, hb]
        exact ⟨by linarith only [neg_abs_le (e * b * rb), ha],
          by linarith only [le_abs_self (e * b * rb), ha]⟩
      have hq (e1 e2 : ℝ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) := by
        have he1a : |e1| = 1 := by rcases he1 with rfl | rfl <;> norm_num
        have he2a : |e2| = 1 := by rcases he2 with rfl | rfl <;> norm_num
        obtain ⟨hm00, hm00p⟩ := hpm (b := b1) (x := x1) he1a rfl
        obtain ⟨hm11, hm11p⟩ := hpm (b := bb2) (x := x2) he2a (by rw [habs_bb2])
        exact quadrantRectSet_shoelace_le_and_nonneg (m00 := 1 + e1 * b1 * rb)
          (m00p := 1 - e1 * b1 * rb) (m01 := -e2 * b1 * vx) (m10 := -e1 * bb2 * vy)
          (m11 := 1 + e2 * bb2 * rb) (m11p := 1 - e2 * bb2 * rb)
          h1mx1 h1mx2 hdetM hdetM2 hdet_def_uv hdet_sum_uv (by positivity) (by positivity)
          (abs_nonneg ξ) (abs_nonneg η) hm00 hm00p hm11 hm11p
          (by simp only [abs_mul, abs_neg, he2a, one_mul, abs_of_nonneg hvx, u1]; rfl)
          (by simp only [abs_mul, abs_neg, he1a, one_mul, habs_bb2, abs_of_nonneg hvy]; rfl)
          (hd_quad_pos hrb.le hvx hvy h1mx1 h1mx2 hdetM he1 he2 habs_bb2)
          hk1_ineq hk2_ineq hu1B_le hu2A_le
      obtain ⟨h1, hn1⟩ := hq 1 1 (.inl rfl) (.inl rfl)
      obtain ⟨h2, hn2⟩ := hq 1 (-1) (.inl rfl) (.inr rfl)
      obtain ⟨h3, hn3⟩ := hq (-1) 1 (.inr rfl) (.inl rfl)
      obtain ⟨h4, hn4⟩ := hq (-1) (-1) (.inr rfl) (.inr rfl)
      simp only [one_mul, neg_one_mul, neg_neg,
        show ∀ x y : ℝ, 1 + -x * y = 1 - x * y from fun _ _ => by ring,
        show ∀ x y : ℝ, 1 - -x * y = 1 + x * y from fun _ _ => by ring]
        at h1 h2 h3 h4 hn1 hn2 hn3 hn4
      refine (volume_planarRectSet_le_sum_quadrants b1 bb2 rb vx vy |ξ| |η|).trans
        ((add_le_add (add_le_add (add_le_add h1 h2) h3) h4).trans ?_)
      rw [← ENNReal.ofReal_add hn1 hn2, ← ENNReal.ofReal_add (by positivity) hn3,
        ← ENNReal.ofReal_add (by positivity) hn4]
      exact ENNReal.ofReal_le_ofReal
        (pair_quadrant_rational_sum_le hrb.le hvx hvy hx1 hx2 hdetM habs_bb2 hbb2_sq)

end Cslib.Circuits.Frontier.Gaussian.PairBound
