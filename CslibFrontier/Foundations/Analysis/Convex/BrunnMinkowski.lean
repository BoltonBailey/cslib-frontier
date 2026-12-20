/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/Convex/BrunnMinkowski.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration
import Mathlib.Tactic.Positivity

/-!
# The Brunn–Minkowski inequality

This file establishes the multiplicative, additive, and compact convex-combination forms of the
Brunn–Minkowski inequality on finite-dimensional real normed spaces equipped with any additive Haar
measure `μ` ([Gardner2002], Section 4, Theorem 4.1, eqs. (10)–(12), p. 362; Section 7, eq. (22),
pp. 367–368).

Rather than repeating a standalone box-splitting argument, the proof reuses
`Cslib.ForMathlib.MeasureTheory.prekopa_leindler` from
`CslibFrontier.Foundations.Probability.Gaussian.LipschitzConcentration` (imported privately so the
public module interface stays free of probability dependencies):

1. Applying Prékopa–Leindler to the indicator functions of two null-measurable sets `S`, `T` and
   the measurable hull `toMeasurable volume (a • S + b • T)` yields the multiplicative inequality
   on any finite-dimensional real inner product space, without requiring `a • S + b • T` itself to
   be null-measurable (its `Measure` value is its outer measure).
2. Transporting along a continuous linear equivalence `E ≃L[ℝ] EuclideanSpace ℝ (Fin d)` and using
   uniqueness of additive Haar measure extends the multiplicative bound to every additive Haar
   measure `μ` on any finite-dimensional real normed space `E` (`brunn_minkowski_mul`).
3. Homogeneity and normalization of `S` and `T` to unit measure give the additive `ℝ≥0∞`
   Brunn–Minkowski inequality (`brunn_minkowski`) for nontrivial `E` and nonempty null-measurable
   `S`, `T`, handling the zero- and infinite-measure cases by translation invariance.
4. Specializing to nonempty compact sets in `Fin n → ℝ` (`1 ≤ n`) converts the `ℝ≥0∞` bound to
   `.toReal` (`brunn_minkowski_compact`) and yields the scaled affine/convex-combination form
   (`brunn_minkowski_convex_comb_compact`).

These declarations are unregistered foundational Mathlib-candidate statements (pending independent
review before any `CslibFrontierResults/` registration). Relative to [Gardner2002, Section 4,
Theorem 4.1, p. 362; Section 7, eq. (22), p. 368]: (i) we work over any finite-dimensional real
normed space `E` and any additive Haar measure `μ` rather than `(ℝ^n, V_n)`, with `n = finrank ℝ E`
explicitly (`[Nontrivial E]` / `1 ≤ n` in the additive forms); (ii) we omit boundedness (noted as
removable on p. 362) and state the general forms in `ℝ≥0∞`; (iii) rather than requiring the sum set
to be measurable (or replacing `V_n` by inner measure `V_{*n}`, Section 10, p. 374), we pass to its
measurable hull `toMeasurable`, so `μ` gives the outer measure on non-measurable sum sets and agrees
with `V_n` on measurable ones; and (iv) equality characterizations (pp. 363–364) and the
inner-measure/essential-sum variants (pp. 374–375) are not formalized.

## Main results

* `Cslib.ForMathlib.MeasureTheory.brunn_minkowski_mul`: multiplicative Brunn–Minkowski inequality
  `μ S ^ a * μ T ^ b ≤ μ (a • S + b • T)` in `ℝ≥0∞` for `a, b > 0` with `a + b = 1` and
  null-measurable `S`, `T`.
* `Cslib.ForMathlib.MeasureTheory.brunn_minkowski`: additive Brunn–Minkowski inequality
  `μ S ^ (1 / finrank ℝ E) + μ T ^ (1 / finrank ℝ E) ≤ μ (S + T) ^ (1 / finrank ℝ E)` in `ℝ≥0∞`
  for nontrivial `E`, any additive Haar measure `μ`, and nonempty null-measurable `S`, `T`.
* `Cslib.ForMathlib.MeasureTheory.brunn_minkowski_compact`: compact `.toReal` Brunn–Minkowski
  inequality in `Fin n → ℝ` (`1 ≤ n`).
* `Cslib.ForMathlib.MeasureTheory.brunn_minkowski_convex_comb_compact`: compact `.toReal`
  convex-combination Brunn–Minkowski inequality in `Fin n → ℝ` (`1 ≤ n`).

## References

* [R. J. Gardner, *The Brunn-Minkowski inequality*][Gardner2002], Section 1, eq. (2) (p. 355);
  Section 4, Theorem 4.1, eqs. (10)–(12) (p. 362); Section 7, Theorem 7.1 and eq. (22)
  (pp. 367–368); Section 10 (pp. 373–375)
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal Pointwise

namespace Cslib.ForMathlib.MeasureTheory

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma brunn_minkowski_mul_volume {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {S T : Set F} (hS : NullMeasurableSet S volume) (hT : NullMeasurableSet T volume)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    volume S ^ a * volume T ^ b ≤ volume (a • S + b • T) := by
  classical
  set C := toMeasurable (volume : Measure F) (a • S + b • T)
  have hpl := prekopa_leindler (f := S.indicator 1) (g := T.indicator 1)
    (h := C.indicator 1)
    (measurable_const.indicator (measurableSet_toMeasurable volume _)).aemeasurable ha hb hab
    fun x y => by
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ T
      · have hmem : a • x + b • y ∈ C :=
          subset_toMeasurable volume _ (add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))
        simp [hx, hy, hmem]
      · simp [hy, hb]
      · simp [hx, ha]
      · simp [hx, ha]
  rwa [lintegral_indicator_one₀ hS, lintegral_indicator_one₀ hT,
    lintegral_indicator_one (measurableSet_toMeasurable volume _), measure_toMeasurable] at hpl

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma nullMeasurableSet_image_cle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} (e : E ≃L[ℝ] F) {c : ℝ≥0} (hc : c ≠ 0)
    (hμ : μ.map e = c • ν) {S : Set E} (hS : NullMeasurableSet S μ) :
    NullMeasurableSet (e '' S) ν := by
  have heq : e '' S = e.symm ⁻¹' S := e.toEquiv.image_eq_preimage_symm S
  rw [heq]
  have hmap : NullMeasurableSet (e.symm ⁻¹' S) (μ.map e) := by
    refine hS.preimage ⟨e.symm.continuous.measurable.aemeasurable, ?_⟩
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
      show (⇑e.symm ∘ ⇑e) = id from funext e.symm_apply_apply, Measure.map_id]
  rw [hμ] at hmap
  exact hmap.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.mpr hc))

/-- Multiplicative Brunn–Minkowski inequality in `ℝ≥0∞` for an additive Haar measure `μ` on a
finite-dimensional real normed space `E` (unregistered Mathlib-candidate step after [Gardner2002],
Section 7, eq. (22), pp. 367–368). For `a, b > 0` with `a + b = 1` and null-measurable `S`, `T`,
`μ S ^ a * μ T ^ b ≤ μ (a • S + b • T)`. Unlike eq. (22) for bounded measurable sets in `ℝ^n`, this
drops boundedness and nonemptiness and requires no measurability on `a • S + b • T` (passing to its
measurable hull `toMeasurable`, so `μ` evaluates the outer measure when not measurable). -/
theorem brunn_minkowski_mul {S T : Set E} (hS : NullMeasurableSet S μ)
    (hT : NullMeasurableSet T μ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    μ S ^ a * μ T ^ b ≤ μ (a • S + b • T) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F :=
    ((Module.finBasis ℝ E).equivFun.trans
      (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  set c : ℝ≥0 := Measure.addHaarScalarFactor (μ.map e) volume
  have hc : c ≠ 0 := (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map e) volume).ne'
  have hμ : μ.map e = c • (volume : Measure F) := Measure.isAddLeftInvariant_eq_smul _ _
  have he (A : Set E) : μ A = (c : ℝ≥0∞) * volume (e '' A) := by
    have hme := e.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) (e '' A)
    have hpre : e.toHomeomorph.toMeasurableEquiv ⁻¹' (e '' A) = A := e.injective.preimage_image A
    rw [hpre] at hme
    rw [← hme, show (e.toHomeomorph.toMeasurableEquiv : E → F) = e from rfl, hμ,
      FunLike.coe_smul, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hcore := brunn_minkowski_mul_volume (nullMeasurableSet_image_cle e hc hμ hS)
    (nullMeasurableSet_image_cle e hc hμ hT) ha hb hab
  have himg : e '' (a • S + b • T) = a • (e '' S) + b • (e '' T) := by
    simp only [image_add, image_smul_setₛₗ, RingHom.id_apply]
  rw [he S, he T, he (a • S + b • T), himg,
    ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    mul_mul_mul_comm, ← ENNReal.rpow_add _ _ (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top,
    hab, ENNReal.rpow_one]
  exact mul_le_mul_right hcore _

private lemma nullMeasurableSet_smul_inv {S : Set E} (hS : NullMeasurableSet S μ)
    {r : ℝ} (hr : r ≠ 0) : NullMeasurableSet (r⁻¹ • S) μ := by
  have hpre : r⁻¹ • S = (fun x : E => r • x) ⁻¹' S := by
    simpa only [inv_inv] using (preimage_smul_inv₀ (inv_ne_zero hr) S).symm
  rw [hpre]
  refine hS.preimage ⟨(continuous_const_smul r).measurable.aemeasurable, ?_⟩
  rw [Measure.map_addHaar_smul μ hr]
  exact Measure.smul_absolutelyContinuous

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measure_le_measure_add_right {S T : Set E} (hT : T.Nonempty) :
    μ S ≤ μ (S + T) := by
  obtain ⟨y, hy⟩ := hT
  rw [← measure_preimage_add_right μ (-y) S]
  exact measure_mono fun z hz => ⟨z + (-y), hz, y, hy, neg_add_cancel_right z y⟩

private lemma measure_inv_rpow_smul [Nontrivial E] {S : Set E} (hS0 : μ S ≠ 0) (hSt : μ S ≠ ⊤) :
    μ (((μ S).toReal ^ (1 / (Module.finrank ℝ E : ℝ)))⁻¹ • S) = 1 := by
  set n := Module.finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have htr : 0 < (μ S).toReal := ENNReal.toReal_pos hS0 hSt
  rw [Measure.addHaar_smul, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul htr.le,
    one_div_mul_cancel hn.ne', Real.rpow_one, abs_of_pos (inv_pos.mpr htr),
    ENNReal.ofReal_inv_of_pos htr, ENNReal.ofReal_toReal hSt, ENNReal.inv_mul_cancel hS0 hSt]

/-- Additive Brunn–Minkowski inequality in `ℝ≥0∞` for an additive Haar measure `μ` on a
nontrivial finite-dimensional real normed space `E` (unregistered Mathlib-candidate step after
[Gardner2002], Section 4, Theorem 4.1 and eq. (11) with coefficients omitted, p. 362). For nonempty
null-measurable `S`, `T`, `μ S ^ (1 / finrank ℝ E) + μ T ^ (1 / finrank ℝ E) ≤
μ (S + T) ^ (1 / finrank ℝ E)`. Unlike Theorem 4.1, boundedness is omitted and no measurability is
required on `S + T` (its `Measure` value is its outer measure when not measurable). -/
theorem brunn_minkowski [Nontrivial E] {S T : Set E} (hS : NullMeasurableSet S μ)
    (hSne : S.Nonempty) (hT : NullMeasurableSet T μ) (hTne : T.Nonempty) :
    μ S ^ (1 / (Module.finrank ℝ E : ℝ)) + μ T ^ (1 / (Module.finrank ℝ E : ℝ)) ≤
      μ (S + T) ^ (1 / (Module.finrank ℝ E : ℝ)) := by
  set n := Module.finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hp : (0 : ℝ) < 1 / n := by positivity
  have hSle : μ S ≤ μ (S + T) := measure_le_measure_add_right hTne
  have hTle : μ T ≤ μ (S + T) := add_comm T S ▸ measure_le_measure_add_right hSne
  by_cases hS0 : μ S = 0
  · rw [hS0, ENNReal.zero_rpow_of_pos hp, zero_add]
    exact ENNReal.rpow_le_rpow hTle hp.le
  by_cases hT0 : μ T = 0
  · rw [hT0, ENNReal.zero_rpow_of_pos hp, add_zero]
    exact ENNReal.rpow_le_rpow hSle hp.le
  by_cases hSt : μ S = ⊤
  · have htop : μ (S + T) = ⊤ := top_unique (hSt ▸ hSle)
    rw [htop, ENNReal.top_rpow_of_pos hp]
    exact le_top
  by_cases hTt : μ T = ⊤
  · have htop : μ (S + T) = ⊤ := top_unique (hTt ▸ hTle)
    rw [htop, ENNReal.top_rpow_of_pos hp]
    exact le_top
  set u : ℝ := (μ S).toReal ^ (1 / (n : ℝ))
  set v : ℝ := (μ T).toReal ^ (1 / (n : ℝ))
  have hu : 0 < u := Real.rpow_pos_of_pos (ENNReal.toReal_pos hS0 hSt) _
  have hv : 0 < v := Real.rpow_pos_of_pos (ENNReal.toReal_pos hT0 hTt) _
  have huv : 0 < u + v := add_pos hu hv
  have hmul := brunn_minkowski_mul (nullMeasurableSet_smul_inv hS hu.ne')
    (nullMeasurableSet_smul_inv hT hv.ne') (div_pos hu huv) (div_pos hv huv)
    (by rw [← add_div, div_self huv.ne'])
  have hcomb : (u / (u + v)) • (u⁻¹ • S) + (v / (u + v)) • (v⁻¹ • T) = (u + v)⁻¹ • (S + T) := by
    rw [smul_smul, smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hu.ne', one_mul,
      div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hv.ne', one_mul, smul_add]
  rw [measure_inv_rpow_smul hS0 hSt, measure_inv_rpow_smul hT0 hTt, ENNReal.one_rpow,
    ENNReal.one_rpow, one_mul, hcomb, Measure.addHaar_smul,
    abs_of_pos (pow_pos (inv_pos.mpr huv) n), inv_pow,
    ENNReal.ofReal_inv_of_pos (pow_pos huv n)] at hmul
  have hpow : ENNReal.ofReal ((u + v) ^ n) ≤ μ (S + T) := by
    have hmul' := mul_le_mul_right hmul (ENNReal.ofReal ((u + v) ^ n))
    rwa [mul_one, ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (pow_pos huv n)).ne'
      ENNReal.ofReal_ne_top, one_mul] at hmul'
  have hrpow := ENNReal.rpow_le_rpow hpow hp.le
  rw [ENNReal.ofReal_rpow_of_pos (pow_pos huv n), ← Real.rpow_natCast, ← Real.rpow_mul huv.le,
    mul_one_div_cancel hn.ne', Real.rpow_one, ENNReal.ofReal_add hu.le hv.le,
    ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hS0 hSt),
    ← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hT0 hTt),
    ENNReal.ofReal_toReal hSt, ENNReal.ofReal_toReal hTt] at hrpow
  exact hrpow

end General

section Compact

/-- Compact Brunn–Minkowski inequality in `Fin n → ℝ` (`1 ≤ n`) expressed with `.toReal`
(unregistered Mathlib-candidate specialization of `brunn_minkowski`, after [Gardner2002], Section 4,
Theorem 4.1 and eq. (11) with coefficients omitted, p. 362). For nonempty compact sets `S`, `T`,
`(volume S).toReal ^ (1 / n) + (volume T).toReal ^ (1 / n) ≤ (volume (S + T)).toReal ^ (1 / n)`. -/
theorem brunn_minkowski_compact {n : ℕ} (hn : 1 ≤ n) {S T : Set (Fin n → ℝ)}
    (hSc : IsCompact S) (hSne : S.Nonempty) (hTc : IsCompact T) (hTne : T.Nonempty) :
    (volume S).toReal ^ (1 / (n : ℝ)) + (volume T).toReal ^ (1 / (n : ℝ)) ≤
      (volume (S + T)).toReal ^ (1 / (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  have hbm := brunn_minkowski (μ := (volume : Measure (Fin n → ℝ)))
    hSc.nullMeasurableSet hSne hTc.nullMeasurableSet hTne
  rw [Module.finrank_fin_fun] at hbm
  have hp : (0 : ℝ) ≤ 1 / n := by positivity
  have h := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg hp (hSc.add hTc).measure_lt_top.ne) hbm
  rwa [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hp hSc.measure_lt_top.ne)
    (ENNReal.rpow_ne_top_of_nonneg hp hTc.measure_lt_top.ne),
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h

private lemma toReal_volume_smul_rpow {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (S : Set (Fin n → ℝ)) :
    (volume (c • S)).toReal ^ (1 / (n : ℝ)) = |c| * (volume S).toReal ^ (1 / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Real.mul_rpow (abs_nonneg _) ENNReal.toReal_nonneg,
    abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c),
    mul_one_div_cancel hnR.ne', Real.rpow_one]

/-- Compact convex-combination Brunn–Minkowski inequality in `Fin n → ℝ` (`1 ≤ n`) expressed with
`.toReal` (unregistered Mathlib-candidate statement after [Gardner2002], Section 4, Theorem 4.1,
eq. (10), p. 362). Applies in particular to convex combinations `t ∈ Set.Icc 0 1`; the range
hypotheses `0 ≤ t ≤ 1` are omitted because `volume (c • S) = |c| ^ n * volume S` and `r ≤ |r|`
establish the bound for all `t : ℝ`. -/
theorem brunn_minkowski_convex_comb_compact {n : ℕ} (hn : 1 ≤ n) {S T : Set (Fin n → ℝ)}
    (hSc : IsCompact S) (hSne : S.Nonempty) (hTc : IsCompact T) (hTne : T.Nonempty) (t : ℝ) :
    (1 - t) * (volume S).toReal ^ (1 / (n : ℝ)) + t * (volume T).toReal ^ (1 / (n : ℝ)) ≤
      (volume ((1 - t) • S + t • T)).toReal ^ (1 / (n : ℝ)) := by
  have hbm := brunn_minkowski_compact hn (hSc.smul (1 - t)) hSne.smul_set
    (hTc.smul t) hTne.smul_set
  rw [toReal_volume_smul_rpow hn, toReal_volume_smul_rpow hn] at hbm
  exact (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))).trans hbm

-- Checked witness on the 2-dimensional unit cube (equality `1 + 1 = 2` for `Q + Q = 2 • Q`).
private example :
    let Q : Set (Fin 2 → ℝ) := Icc 0 1
    (volume Q).toReal ^ (1 / (2 : ℝ)) + (volume Q).toReal ^ (1 / (2 : ℝ)) = 2 ∧
      (volume Q).toReal ^ (1 / (2 : ℝ)) + (volume Q).toReal ^ (1 / (2 : ℝ)) ≤
        (volume (Q + Q)).toReal ^ (1 / (2 : ℝ)) := by
  refine ⟨?_, brunn_minkowski_compact (by norm_num) isCompact_Icc
    ⟨0, left_mem_Icc.mpr zero_le_one⟩ isCompact_Icc ⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hQ : volume (Icc (0 : Fin 2 → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
  rw [hQ]
  norm_num

-- Checked witness exercising `brunn_minkowski_convex_comb_compact` at `t = 1 / 2`.
private example :
    let Q : Set (Fin 2 → ℝ) := Icc 0 1
    (1 - (1 / 2 : ℝ)) * (volume Q).toReal ^ (1 / (2 : ℝ)) +
        (1 / 2 : ℝ) * (volume Q).toReal ^ (1 / (2 : ℝ)) ≤
      (volume ((1 - (1 / 2 : ℝ)) • Q + (1 / 2 : ℝ) • Q)).toReal ^ (1 / (2 : ℝ)) :=
  brunn_minkowski_convex_comb_compact (by norm_num) isCompact_Icc ⟨0, left_mem_Icc.mpr zero_le_one⟩
    isCompact_Icc ⟨0, left_mem_Icc.mpr zero_le_one⟩ (1 / 2)

-- Checked witness showing `1 ≤ n` cannot be dropped (`Fin 0 → ℝ` gives `1 + 1 > 1`).
private example :
    ¬ ((volume (univ : Set (Fin 0 → ℝ))).toReal ^ (1 / (0 : ℝ)) +
        (volume (univ : Set (Fin 0 → ℝ))).toReal ^ (1 / (0 : ℝ)) ≤
      (volume ((univ : Set (Fin 0 → ℝ)) + univ)).toReal ^ (1 / (0 : ℝ))) := by
  simp

end Compact

end Cslib.ForMathlib.MeasureTheory
