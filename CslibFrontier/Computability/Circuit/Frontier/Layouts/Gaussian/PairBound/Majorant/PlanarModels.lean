/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Majorant.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness of planar certificate stages 1–3 and exterior/interior models

This module proves soundness for the first four stages of the planar leaf verifier `Cert.chkPlanar`:
the Gaussian expectation bound and basic box geometry (`planarStage1_sound`), the conditioned
majorant coefficient bounds (`planarStage2_sound`), the midpoint secant/tangent linearizations of
`1 / √D` and `1 / (D * √D)` (`planarStage3_sound`), and the exterior and interior planar models
(`planarStageModel_sound`).

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.PlanarS1Valid`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.PlanarS2Valid`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.PlanarS3Valid`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.PlanarModelValid`: stage-by-stage semantic
  postconditions carried from stages 1–3 and the model stage into `Majorant.PlanarCert`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.planarWeight`: shared Gaussian residual
  weight `valI st.expectation.upper * √(pairK00 u * pairK11 u) / (4 * π * √(pairD u))`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.planarStage1_sound`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.planarStage2_sound`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.planarStage3_sound`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.planarStageModel_sound`: soundness of
  `Cert.planarStage1`, `Cert.planarStage2`, `Cert.planarStage3`, and `Cert.planarStageModel`.

## Implementation notes

Symmetric per-marginal calculations in `planarModelOut_sound` (`bK_linear_split`) and
`planarModelIn_sound` (`planarModelIn_marginal_bound`) are factored into shared private lemmas
called once per marginal (`0` and `1`). Intermediate interior-model invariants (`ModelIn1Valid`)
use named `Prop` structure fields rather than nested conjunction tuples.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Stage 1: expectation bound and box/table invariants -/

private theorem checkCexOk_sound {bound : Cert.ExpectationBound} {absK01 kk : Cert.Ival}
    {K00 K11 K01 : ℝ}
    (hcex_nn : 0 ≤ valI bound.upper)
    (habs : MemI |K01| absK01) (hkk : MemI (K00 * K11) kk)
    (hok : Cert.checkCexOk bound absK01 kk = true) :
    ∀ w_u w_v : E, ‖w_u‖ ^ 2 = K00 → ‖w_v‖ ^ 2 = K11 → ⟪w_u, w_v⟫ = K01 →
      ∫ x, |⟪w_u, x⟫| * |⟪w_v, x⟫| ∂stdGaussian E ≤
        valI bound.upper * √(‖w_u‖ ^ 2 * ‖w_v‖ ^ 2) := by
  intro w_u w_v hwu hwv hwuv
  cases bound with
  | unit =>
    simpa only [Cert.ExpectationBound.upper, valI_certScale, one_mul] using
      integral_abs_mul_abs_le_sqrt_prod w_u w_v
  | determinant hi =>
    -- Determinant bound: `(2 / π) * K00 * K11 / √(K00 * K11 - K01 ^ 2) ≤ valI hi * √(K00 * K11)`.
    dsimp only [Cert.ExpectationBound.upper] at hcex_nn ⊢
    unfold Cert.checkCexOk at hok
    simp only [bindIval_eq] at hok
    split_ifs at hok with hdet_le
    rw [Bool.not_eq_true, ible_false_iff] at hdet_le
    rw [ible_iff] at hok
    have hsq_k01 : K01 ^ 2 ≤ valI (Cert.ivSq absK01).hi :=
      sq_abs K01 ▸ (memI_sq habs).le_hi
    have hB_nn : 0 ≤ valI (Cert.ivSq absK01).hi := (sq_nonneg K01).trans hsq_k01
    set A := valI kk.lo
    set B := valI (Cert.ivSq absK01).hi
    have hdet_m := memI_sub (memI_const kk.lo) (memI_const (Cert.ivSq absK01).hi)
    have hAB_pos : 0 < A - B := lt_of_lt_of_le (valI_pos hdet_le) hdet_m.lo_le
    have hdet_K : 0 < K00 * K11 - K01 ^ 2 := by linarith [hkk.lo_le]
    have hdet_real : 0 < ‖w_u‖ ^ 2 * ‖w_v‖ ^ 2 - ⟪w_u, w_v⟫ ^ 2 := by rwa [hwu, hwv, hwuv]
    have hA_pos : 0 < A := by linarith
    have hKK_pos : 0 < K00 * K11 := lt_of_lt_of_le hA_pos hkk.lo_le
    have hlhs_m := memI_mul memI_twoOverPiSq (memI_const kk.lo)
    have hrhs_m := memI_mul (memI_sq (memI_const hi)) hdet_m
    have hineq_A : (2 / π) ^ 2 * A ≤ (valI hi) ^ 2 * (A - B) :=
      hlhs_m.le_hi.trans ((valI_mono hok).trans hrhs_m.lo_le)
    have hc_ge : (2 / π) ^ 2 ≤ (valI hi) ^ 2 := le_of_mul_le_mul_right
      (hineq_A.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))) hA_pos
    have hineq_KK : (2 / π) ^ 2 * (K00 * K11) ≤ (valI hi) ^ 2 * (K00 * K11 - K01 ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right hc_ge (by linarith [hkk.lo_le] : 0 ≤ K00 * K11 - A),
        mul_le_mul_of_nonneg_left (by linarith : K00 * K11 - B ≤ K00 * K11 - K01 ^ 2)
          (sq_nonneg (valI hi))]
    refine (integral_abs_mul_abs_le_div_sqrt hdet_real).trans ?_
    rw [hwu, hwv, hwuv, div_le_iff₀ (sqrt_pos.mpr hdet_K)]
    have hsq_le : (2 / π * (K00 * K11)) ^ 2 ≤
        (valI hi * √(K00 * K11) * √(K00 * K11 - K01 ^ 2)) ^ 2 := by
      simp only [mul_pow, sq_sqrt hKK_pos.le, sq_sqrt hdet_K.le]
      nlinarith [hineq_KK, hKK_pos]
    nlinarith [show 0 ≤ valI hi * √(K00 * K11) * √(K00 * K11 - K01 ^ 2) by positivity]
  | correlation hi rhoLo rhoHi =>
    -- Correlation-interval cubic bound on `hCub ρ` across `[valI rhoLo, valI rhoHi]`.
    dsimp only [Cert.ExpectationBound.upper] at hcex_nn ⊢
    unfold Cert.checkCexOk at hok
    dsimp only at hok
    split_ifs at hok with g1 g2
    simp only [Bool.and_eq_true, ible_iff] at hok
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, iblt_false_iff, ible_false_iff] at g1 g2
    rcases g1 with ⟨⟨⟨hr0_i, hr01_i⟩, hr1_i⟩, hkk_i⟩
    have hr0_nn : 0 ≤ valI rhoLo := valI_nonneg hr0_i
    have hr01 : valI rhoLo ≤ valI rhoHi := valI_mono hr01_i
    have hr1_le : valI rhoHi ≤ 1 := (valI_mono hr1_i).trans_eq valI_certScale
    have hKK_pos : 0 < ‖w_u‖ ^ 2 * ‖w_v‖ ^ 2 := by
      rw [hwu, hwv]
      exact lt_of_lt_of_le (valI_pos hkk_i) hkk.lo_le
    have hlo_r : (valI rhoLo) ^ 2 * (‖w_u‖ ^ 2 * ‖w_v‖ ^ 2) ≤ ⟪w_u, w_v⟫ ^ 2 := by
      rw [hwu, hwv, hwuv, ← sq_abs K01]
      exact (by memI_auto : MemI ((valI rhoLo) ^ 2 * (K00 * K11)) _).le_hi.trans
        ((valI_mono g2.1).trans (memI_sq habs).lo_le)
    have hhi_r : ⟪w_u, w_v⟫ ^ 2 ≤ (valI rhoHi) ^ 2 * (‖w_u‖ ^ 2 * ‖w_v‖ ^ 2) := by
      rw [hwu, hwv, hwuv, ← sq_abs K01]
      exact (memI_sq habs).le_hi.trans
        ((valI_mono g2.2).trans (by memI_auto : MemI ((valI rhoHi) ^ 2 * (K00 * K11)) _).lo_le)
    have hcub_le (ri : Int) (hri : (Cert.cubicCorrelation ri).hi ≤ hi) :
        hCub (valI ri) ≤ valI hi := by
      have hm : MemI (hCub (valI ri)) (Cert.cubicCorrelation ri) := by
        rw [show hCub (valI ri) = valI ri + 8 / (3 * π) * ((1 - valI ri) *
            (1 - valI ri + (valI ri) ^ 2 / 2)) by unfold hCub; ring]
        unfold Cert.cubicCorrelation
        simp only [bindIval_eq]
        memI_auto [three_pi_lo_pos]
      exact hm.le_hi.trans (valI_mono hri)
    refine (integral_abs_mul_abs_le_cubic_corr hr0_nn hr01 hr1_le hKK_pos hlo_r hhi_r).trans ?_
    rw [mul_comm]
    gcongr
    exact max_le (hcub_le rhoLo hok.1) (hcub_le rhoHi hok.2)

private theorem starQI_rmin_nonneg {ia : Nat} {q : Cert.QuadI} (hq : Cert.starQI ia = some q) :
    0 ≤ q.rmin := by
  match ia with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    injection hq with hq'
    subst hq'
    decide
  | _ + 7 => cases hq

/-- Semantic invariants certified by `Cert.planarStage1`. -/
structure PlanarS1Valid (u : Fin 4 → E) (b : Cert.BoxI) (st : Cert.PlanarStep)
    (s1 : Cert.PlanarS1) : Prop where
  /-- Nonnegativity of the box lower bound `b.o10`. -/
  ho10 : 0 ≤ b.o10
  /-- Nonnegativity of the box lower bound `b.o20`. -/
  ho20 : 0 ≤ b.o20
  /-- Nonnegativity of the box lower bound `b.a0`. -/
  ha0 : 0 ≤ b.a0
  /-- Nonnegativity of the box lower bound `b.b0`. -/
  hb0 : 0 ≤ b.b0
  /-- Nonnegativity of the positive Schur multiplier `valI st.lam`. -/
  hlam : 0 ≤ valI st.lam
  /-- Nonnegativity of the negative Schur multiplier `valI st.lamM`. -/
  hlamM : 0 ≤ valI st.lamM
  /-- Positivity of the AM-GM balancing ratio `valI st.rxy`. -/
  hrxy : 0 < valI st.rxy
  /-- Positivity of the integer ratio `st.rxy`. -/
  hrxy_i : 0 < st.rxy
  /-- Positivity of the lower `√D` bound `valI st.slo`. -/
  hslo : 0 < valI st.slo
  /-- Positivity of the integer lower bound `st.slo`. -/
  hslo_i : 0 < st.slo
  /-- Positivity of the upper `√D` bound `valI st.shi`. -/
  hshi : 0 < valI st.shi
  /-- Positivity of the tangent anchor `valI st.sm`. -/
  hsm : 0 < valI st.sm
  /-- Nonnegativity of the certified expectation factor. -/
  hcex : 0 ≤ valI st.expectation.upper
  /-- Positivity of the midpoint inner product `pairRb u`. -/
  hrb_pos : 0 < pairRb u
  /-- Planar admissibility ratio `pairVx u * pairVy u ≤ 2 * pairRb u ^ 2`. -/
  hvxy : pairVx u * pairVy u ≤ 2 * pairRb u ^ 2
  /-- Positivity of the integer determinant lower bound `s1.dIv.lo`. -/
  hdIv_pos : 0 < s1.dIv.lo
  /-- Positivity of the real determinant `pairD u`. -/
  hD_pos : 0 < pairD u
  /-- Interval enclosure of `pairVx u`. -/
  hvx_m : MemI (pairVx u) s1.vx
  /-- Interval enclosure of `pairVy u`. -/
  hvy_m : MemI (pairVy u) s1.vy
  /-- Interval enclosure of `pairD u`. -/
  hd_m : MemI (pairD u) s1.dIv
  /-- Squared lower bound `(valI st.slo) ^ 2 ≤ valI s1.dIv.lo`. -/
  hslo_sq : (valI st.slo) ^ 2 ≤ valI s1.dIv.lo
  /-- Lower bound `valI st.slo ≤ √(pairD u)`. -/
  hslo_sD : valI st.slo ≤ √(pairD u)
  /-- Upper bound `√(pairD u) ≤ valI st.shi`. -/
  hshi_sD : √(pairD u) ≤ valI st.shi
  /-- Tangent validity bound `3 * pairD u ≤ 5 * (valI st.sm) ^ 2`. -/
  h35 : 3 * pairD u ≤ 5 * (valI st.sm) ^ 2
  /-- Quadratic `arccos` majorant for `⟪u 0, u 1⟫`. -/
  hqa : 0 ≤ (s1.qa.c2 : ℝ) ∧ arccos ⟪u 0, u 1⟫ ≤ quadEval s1.qa (pairSab u)
  /-- Quadratic `arccos` majorant for `⟪u 2, u 3⟫`. -/
  hqb : 0 ≤ (s1.qb.c2 : ℝ) ∧ arccos ⟪u 2, u 3⟫ ≤ quadEval s1.qb (pairScd u)
  /-- Quadratic `arccos` majorant for `⟪u 0, u 2⟫`. -/
  hqc0 : 0 ≤ (s1.qc0.c2 : ℝ) ∧ arccos ⟪u 0, u 2⟫ ≤ quadEval s1.qc0 ⟪u 0, u 2⟫
  /-- Quadratic `arccos` majorant for `⟪u 1, u 3⟫`. -/
  hqc1 : 0 ≤ (s1.qc1.c2 : ℝ) ∧ arccos ⟪u 1, u 3⟫ ≤ quadEval s1.qc1 ⟪u 1, u 3⟫
  /-- Quadratic `arccos` majorant for `⟪u 0, u 3⟫`. -/
  hqc2 : 0 ≤ (s1.qc2.c2 : ℝ) ∧ arccos ⟪u 0, u 3⟫ ≤ quadEval s1.qc2 ⟪u 0, u 3⟫
  /-- Quadratic `arccos` majorant for `⟪u 1, u 2⟫`. -/
  hqc3 : 0 ≤ (s1.qc3.c2 : ℝ) ∧ arccos ⟪u 1, u 2⟫ ≤ quadEval s1.qc3 ⟪u 1, u 2⟫
  /-- Interval enclosure of `pairK00 u`. -/
  hk00_m : MemI (pairK00 u) s1.k00
  /-- Interval enclosure of `pairK11 u`. -/
  hk11_m : MemI (pairK11 u) s1.k11
  /-- Interval enclosure of `|pairK01 u|`. -/
  hk01_m : MemI |pairK01 u| s1.absK01
  /-- Interval enclosure of `pairK00 u * pairK11 u`. -/
  hkk_m : MemI (pairK00 u * pairK11 u) s1.kk
  /-- Certified Gaussian absolute-product expectation bound on residual vectors. -/
  hcorr : ∀ w_u w_v : E,
    ‖w_u‖ ^ 2 = pairK00 u → ‖w_v‖ ^ 2 = pairK11 u → ⟪w_u, w_v⟫ = pairK01 u →
    ∫ x, |⟪w_u, x⟫| * |⟪w_v, x⟫| ∂stdGaussian E ≤
      valI st.expectation.upper * √(‖w_u‖ ^ 2 * ‖w_v‖ ^ 2)

theorem planarStage1_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {s1 : Cert.PlanarS1}
    (hs1 : Cert.planarStage1 b st = some s1)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b) :
    PlanarS1Valid u b st s1 := by
  -- Step 1: Unpack `planarStage1` and `planarStage1a` guards and polynomial table lookups.
  unfold Cert.planarStage1 at hs1
  split at hs1
  · cases hs1
  rename_i s1a hs1a
  simp only [bindIval_eq] at hs1
  split_ifs at hs1 with hcex_ok
  injection hs1 with hs1_eq
  subst hs1_eq
  unfold Cert.planarStage1a at hs1a
  split_ifs at hs1a with g1 g2
  obtain ⟨qa, qb, qc0, qc1, qc2, qc3, hqa, hqb, hqc0, hqc1, hqc2, hqc3, hs1a⟩ :=
    match_quad6 (Option.some_ne_none s1a) st.ia st.ib st.ic0 st.ic1 st.ic2 st.ic3 _ hs1a
  simp only [bindInt_eq, bindIval_eq] at hs1a
  split_ifs at hs1a with g3 g4 g5
  injection hs1a with hs1a_eq
  subst hs1a_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, iblt_false_iff,
    ible_false_iff] at g1 g2 g3 g4 g5
  rcases g1 with ⟨⟨⟨⟨⟨ho10, ho20⟩, _⟩, _⟩, _⟩, _⟩
  rcases g2 with ⟨⟨⟨⟨⟨⟨hlam_i, hlamM_i⟩, hrxy_i⟩, hslo_i⟩, hshi_i⟩, hsm_i⟩, hcex_i⟩
  rcases g3 with ⟨⟨⟨⟨⟨ga, gb⟩, gc0⟩, gc1⟩, gc2⟩, gc3⟩
  rcases g5 with ⟨⟨⟨hd_i, hslo_sq_i⟩, hshi_sq_i⟩, h35_i⟩
  -- Step 2: Enclose `pairVx`, `pairVy`, `pairD`, `√(pairD u)`, and residual Gram entries.
  have hcb := crossBounds_of_memBox hadm ho1 ho12 hm
  have hvx_m := memI_div_ofNat 2 (memI_add memI_one hm.sab)
  have hvy_m := memI_div_ofNat 2 (memI_add memI_one hm.scd)
  have hd_m := memI_sub (memI_mul hvx_m hvy_m) (memI_sq hm.rb)
  have hD_pos := lt_of_lt_of_le (valI_pos hd_i) hd_m.lo_le
  have hvxy : pairVx u * pairVy u ≤ 2 * pairRb u ^ 2 :=
    (memI_mul hvx_m hvy_m).le_hi.trans
      ((valI_mono g4).trans (memI_ofNat_mul 2 (memI_sq hm.rb)).lo_le)
  have hslo_pos := valI_pos hslo_i
  have hshi_pos := valI_pos hshi_i
  have hslo_sq : (valI st.slo) ^ 2 ≤ valI _ :=
    (memI_sq (memI_const st.slo)).le_hi.trans (valI_mono hslo_sq_i)
  have hslo_sD : valI st.slo ≤ √(pairD u) := by
    simpa only [sqrt_sq hslo_pos.le] using sqrt_le_sqrt (hslo_sq.trans hd_m.lo_le)
  have hshi_sD : √(pairD u) ≤ valI st.shi :=
    sqrt_le_iff.mpr ⟨hshi_pos.le,
      hd_m.le_hi.trans ((valI_mono hshi_sq_i).trans (memI_sq (memI_const st.shi)).lo_le)⟩
  have h35 : 3 * pairD u ≤ 5 * (valI st.sm) ^ 2 :=
    (memI_ofNat_mul 3 hd_m).le_hi.trans
      ((valI_mono h35_i).trans (memI_ofNat_mul 5 (memI_sq (memI_const st.sm))).lo_le)
  obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hD_pos
  have hk00_m := memI_ivMax_zero_of_nonneg hK00_nn
    (memI_sub (memI_div_ofNat 2 (memI_sub memI_one hm.sab))
      (memI_divPos (memI_mul (memI_sq hm.o1) hvx_m) hd_m hd_i))
  have hk11_m := memI_ivMax_zero_of_nonneg hK11_nn
    (memI_sub (memI_div_ofNat 2 (memI_sub memI_one hm.scd))
      (memI_divPos (memI_mul (memI_sq hm.o2) hvy_m) hd_m hd_i))
  have hk01_m := memI_abs (memI_add hm.tau
    (memI_divPos (memI_mul (memI_mul hm.o1 hm.o2) hm.rb) hd_m hd_i))
  have hkk_m := memI_mul hk00_m hk11_m
  have hcex_nn : 0 ≤ valI st.expectation.upper := valI_nonneg hcex_i
  refine ⟨ho10, ho20, (starQI_rmin_nonneg hqa).trans ga, (starQI_rmin_nonneg hqb).trans gb,
    valI_nonneg hlam_i, valI_nonneg hlamM_i, valI_pos hrxy_i, hrxy_i,
    hslo_pos, hslo_i, hshi_pos, valI_pos hsm_i, hcex_nn, pairRb_pos hadm,
    hvxy, hd_i, hD_pos, hvx_m, hvy_m, hd_m, hslo_sq, hslo_sD, hshi_sD, h35,
    arccos_le_starQI hqa ((valI_mono ga).trans hm.sab.lo_le) (pairSab_le_one hadm),
    arccos_le_starQI hqb ((valI_mono gb).trans hm.scd.lo_le) (pairScd_le_one hadm),
    arccos_le_crossQI hqc0 ((valI_mono gc0).trans hcb.s0_le) hcb.u02_le_one,
    arccos_le_crossQI hqc1 ((valI_mono gc1).trans hcb.s1_le) hcb.u13_le_one,
    arccos_le_crossQI hqc2 ((valI_mono gc2).trans hcb.s2_le) hcb.u03_le_one,
    arccos_le_crossQI hqc3 ((valI_mono gc3).trans hcb.s3_le) hcb.u12_le_one,
    hk00_m, hk11_m, hk01_m, hkk_m, checkCexOk_sound hcex_nn hk01_m hkk_m hcex_ok⟩

/-! ### Stage 2: conditioned planar majorant coefficients -/

/-- Rescaled coefficient `cuReal` such that `pairCxMax (o / D) v xa xb detM = cuReal * o`. -/
@[expose] noncomputable def cuReal (v D detM omxa omxb opxa opxb : ℝ) : ℝ :=
  v / 2 * max
    (1 / (opxb * omxa ^ 2) + 1 / (omxb * opxa ^ 2) + omxb / detM ^ 2 + 1 / opxa)
    (1 / (omxb * opxa ^ 2) + 1 / (opxb * omxa ^ 2) + 1 / opxb + 1 / (omxa * detM)) / D

private theorem cuReal_mul_eq_pairCxMax {oVal v D xa xb detM : ℝ}
    (ho : 0 ≤ oVal) (hv : 0 ≤ v) (hD : 0 < D) :
    pairCxMax (oVal / D) v xa xb detM =
      cuReal v D detM (1 - xa) (1 - xb) (1 + xa) (1 + xb) * oVal := by
  unfold pairCxMax pairCxp pairCxm cuReal
  rw [mul_comm ((1 + xa) ^ 2), mul_comm ((1 - xa) ^ 2)]
  set wp := 1 / ((1 + xb) * (1 - xa) ^ 2) + 1 / ((1 - xb) * (1 + xa) ^ 2) +
    (1 - xb) / detM ^ 2 + 1 / (1 + xa)
  set wm := 1 / ((1 - xb) * (1 + xa) ^ 2) + 1 / ((1 + xb) * (1 - xa) ^ 2) +
    1 / (1 + xb) + 1 / ((1 - xa) * detM)
  have hmul (w : ℝ) : oVal / D * v / 2 * w = oVal * v / (2 * D) * w := by ring
  rw [hmul wp, hmul wm, ← mul_max_of_nonneg wp wm (by positivity)]
  ring

private theorem calcCuOpt_sound {v D detM omxa omxb opxa opxb : ℝ}
    {vIv dIv detMIv omxaIv omxbIv opxaIv opxbIv cuIv : Cert.Ival}
    (hv : MemI v vIv) (hd : MemI D dIv) (hd_pos : 0 < dIv.lo)
    (hdet : MemI detM detMIv)
    (homxa : MemI omxa omxaIv) (homxb : MemI omxb omxbIv)
    (hopxa : MemI opxa opxaIv) (hopxb : MemI opxb opxbIv)
    (hopt : Cert.calcCuOpt vIv dIv detMIv omxaIv omxbIv opxaIv opxbIv = some cuIv) :
    MemI (cuReal v D detM omxa omxb opxa opxb) cuIv := by
  unfold Cert.calcCuOpt at hopt
  split at hopt
  · cases hopt
  rename_i cd hcd
  simp only [bindIval_eq, Option.some.injEq] at hopt
  subst hopt
  unfold Cert.calcCuDenoms at hcd
  split_ifs at hcd with g1
  simp only [bindIval_eq] at hcd
  split_ifs at hcd with g2
  injection hcd with hcd_eq
  subst hcd_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ible_false_iff] at g1 g2
  rcases g1 with ⟨hopxa_p, hopxb_p⟩
  rcases g2 with ⟨⟨⟨hd1_p, hd2_p⟩, hd3_p⟩, hd4_p⟩
  unfold cuReal
  rw [add_assoc (1 / _ + 1 / _), add_assoc (1 / _ + 1 / _)]
  memI_auto

/-- Semantic invariants certified by `Cert.planarStage2`. -/
structure PlanarS2Valid (u : Fin 4 → E) (s2 : Cert.PlanarS2) : Prop where
  /-- Strict coupling bound `pairX1 u < 1`. -/
  hx1_lt : pairX1 u < 1
  /-- Strict coupling bound `pairX2 u < 1`. -/
  hx2_lt : pairX2 u < 1
  /-- Positivity of the exterior determinant `pairDetM u`. -/
  hdetM_pos : 0 < pairDetM u
  /-- Nonnegativity of the upper bound `valI s2.cxU.hi`. -/
  hcxU_hi_nn : 0 ≤ valI s2.cxU.hi
  /-- Nonnegativity of the upper bound `valI s2.ceU.hi`. -/
  hceU_hi_nn : 0 ≤ valI s2.ceU.hi
  /-- Linear majorant `pairCxMax ... ≤ valI s2.cxU.hi * pairO2 u`. -/
  hcx_le : pairCxMax (pairU2 u) (pairVy u) (pairX1 u) (pairX2 u) (pairDetM u) ≤
    valI s2.cxU.hi * pairO2 u
  /-- Linear majorant `pairCxMax ... ≤ valI s2.ceU.hi * pairO1 u`. -/
  hce_le : pairCxMax (pairU1 u) (pairVx u) (pairX2 u) (pairX1 u) (pairDetM u) ≤
    valI s2.ceU.hi * pairO1 u
  /-- Interval enclosure of `cuReal` for marginal `0`. -/
  hcxU_m : MemI (cuReal (pairVy u) (pairD u) (pairDetM u)
    (1 - pairX1 u) (1 - pairX2 u) (1 + pairX1 u) (1 + pairX2 u)) s2.cxU
  /-- Interval enclosure of `cuReal` for marginal `1`. -/
  hceU_m : MemI (cuReal (pairVx u) (pairD u) (pairDetM u)
    (1 - pairX2 u) (1 - pairX1 u) (1 + pairX2 u) (1 + pairX1 u)) s2.ceU
  /-- Interval enclosure of `pairU1 u`. -/
  hu1_m : MemI (pairU1 u) s2.u1
  /-- Interval enclosure of `pairU2 u`. -/
  hu2_m : MemI (pairU2 u) s2.u2
  /-- Interval enclosure of `pairX1 u`. -/
  hx1_m : MemI (pairX1 u) s2.x1
  /-- Interval enclosure of `pairX2 u`. -/
  hx2_m : MemI (pairX2 u) s2.x2
  /-- Interval enclosure of `pairP u`. -/
  hp_m : MemI (pairP u) s2.pIv
  /-- Interval enclosure of `1 - pairX1 u`. -/
  homx1_m : MemI (1 - pairX1 u) s2.omx1
  /-- Interval enclosure of `1 - pairX2 u`. -/
  homx2_m : MemI (1 - pairX2 u) s2.omx2
  /-- Interval enclosure of `pairDetM u`. -/
  hdetM_m : MemI (pairDetM u) s2.detM
  /-- Interval enclosure of `1 - pairX1 u ^ 2`. -/
  homx1sq_m : MemI (1 - pairX1 u ^ 2) s2.omx1sq
  /-- Interval enclosure of `(1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)`. -/
  hdenX12_m : MemI ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) s2.denX12
  /-- Positivity of `s2.denX12.lo`. -/
  hdenX12_pos : 0 < s2.denX12.lo
  /-- Interval enclosure of `((1 - pairX1 u) * (1 - pairX2 u)) * pairDetM u`. -/
  hdenO12_m : MemI (((1 - pairX1 u) * (1 - pairX2 u)) * pairDetM u) s2.denO12
  /-- Positivity of `s2.denO12.lo`. -/
  hdenO12_pos : 0 < s2.denO12.lo
  /-- Interval enclosure of `pairCAB`. -/
  hcAB_m : MemI (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u)) s2.cAB

omit [BorelSpace E] in
theorem planarStage2_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {s1 : Cert.PlanarS1}
    {s2 : Cert.PlanarS2} (hs2 : Cert.planarStage2 b s1 = some s2)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) :
    PlanarS2Valid u s2 := by
  unfold Cert.planarStage2 at hs2
  split at hs2
  · cases hs2
  rename_i s2a hs2a
  split at hs2
  swap
  · cases hs2
  rename_i cxU ceU hcx hce
  simp only [bindIval_eq] at hs2
  split_ifs at hs2 with g_den
  injection hs2 with hs2_eq
  subst hs2_eq
  unfold Cert.planarStage2a at hs2a
  simp only [bindIval_eq] at hs2a
  split_ifs at hs2a with gx hdet_le
  injection hs2a with hs2a_eq
  subst hs2a_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ible_false_iff] at gx g_den
  rw [Bool.not_eq_true, ible_false_iff] at hdet_le
  have hu1_m := memI_divPos hm.o1 hv1.hd_m hv1.hdIv_pos
  have hu2_m := memI_divPos hm.o2 hv1.hd_m hv1.hdIv_pos
  have hx1_m := memI_mul hu1_m hm.rb
  have hx2_m := memI_mul hu2_m hm.rb
  have hx1_lt : pairX1 u < 1 := lt_of_le_of_lt hx1_m.le_hi ((valI_lt gx.1).trans_eq valI_certScale)
  have hx2_lt : pairX2 u < 1 := lt_of_le_of_lt hx2_m.le_hi ((valI_lt gx.2).trans_eq valI_certScale)
  have hp_m := memI_mul (memI_mul hu1_m hu2_m) (memI_mul hv1.hvx_m hv1.hvy_m)
  simp only [← mul_assoc] at hp_m
  have homx1_m := memI_sub memI_one hx1_m
  have homx2_m := memI_sub memI_one hx2_m
  have hopx1_m := memI_add memI_one hx1_m
  have hopx2_m := memI_add memI_one hx2_m
  have hdetM_m := memI_sub (memI_mul homx1_m homx2_m) hp_m
  have hdetM_pos := lt_of_lt_of_le (valI_pos hdet_le) hdetM_m.lo_le
  have hcxU_m := calcCuOpt_sound hv1.hvy_m hv1.hd_m hv1.hdIv_pos hdetM_m
    homx1_m homx2_m hopx1_m hopx2_m hcx
  have hceU_m := calcCuOpt_sound hv1.hvx_m hv1.hd_m hv1.hdIv_pos hdetM_m
    homx2_m homx1_m hopx2_m hopx1_m hce
  have ho2_nn : 0 ≤ pairO2 u := ho1.trans ho12
  have hvx_nn : 0 ≤ pairVx u := pairVx_nonneg hadm
  have hvy_nn : 0 ≤ pairVy u := pairVy_nonneg hadm
  have hx1_nn : 0 ≤ pairX1 u := mul_nonneg (div_nonneg ho1 hv1.hD_pos.le) hv1.hrb_pos.le
  have hx2_nn : 0 ≤ pairX2 u := mul_nonneg (div_nonneg ho2_nn hv1.hD_pos.le) hv1.hrb_pos.le
  have hcu_nn {v D detM xa xb : ℝ} (hv_n : 0 ≤ v) (hD_p : 0 < D) (hdM : 0 < detM)
      (ha0 : 0 ≤ xa) (ha1 : xa < 1) (hb0 : 0 ≤ xb) (hb1 : xb < 1) :
      0 ≤ cuReal v D detM (1 - xa) (1 - xb) (1 + xa) (1 + xb) := by
    have : 0 < 1 - xa := sub_pos.mpr ha1
    have : 0 < 1 - xb := sub_pos.mpr hb1
    unfold cuReal
    positivity
  exact ⟨hx1_lt, hx2_lt, hdetM_pos,
    (hcu_nn hvy_nn hv1.hD_pos hdetM_pos hx1_nn hx1_lt hx2_nn hx2_lt).trans hcxU_m.le_hi,
    (hcu_nn hvx_nn hv1.hD_pos hdetM_pos hx2_nn hx2_lt hx1_nn hx1_lt).trans hceU_m.le_hi,
    cuReal_mul_eq_pairCxMax ho2_nn hvy_nn hv1.hD_pos ▸
      mul_le_mul_of_nonneg_right hcxU_m.le_hi ho2_nn,
    cuReal_mul_eq_pairCxMax ho1 hvx_nn hv1.hD_pos ▸ mul_le_mul_of_nonneg_right hceU_m.le_hi ho1,
    hcxU_m, hceU_m, hu1_m, hu2_m, hx1_m, hx2_m, hp_m, homx1_m, homx2_m, hdetM_m,
    by memI_auto, by memI_auto, g_den.1, by memI_auto, g_den.2,
    by
      unfold pairCAB
      memI_auto [g_den.1, g_den.2]⟩

/-! ### Stage 3: midpoint enclosures and secant/tangent bounds on `1 / √D` and `1 / (D * √D)` -/

/-- Semantic invariants certified by `Cert.planarStage3`. -/
structure PlanarS3Valid (u : Fin 4 → E) (b : Cert.BoxI) (s3 : Cert.PlanarS3) : Prop where
  /-- Interval enclosure of the `a`-coordinate midpoint. -/
  haM : MemI (boxMid b.a0 b.a1) s3.aM
  /-- Interval enclosure of the `b`-coordinate midpoint. -/
  hbM : MemI (boxMid b.b0 b.b1) s3.bM
  /-- Interval enclosure of the `r`-coordinate midpoint. -/
  hrM : MemI (boxMid b.r0 b.r1) s3.rM
  /-- Interval enclosure of the `o1`-coordinate midpoint. -/
  ho1M : MemI (boxMid b.o10 b.o11) s3.o1M
  /-- Interval enclosure of the `o2`-coordinate midpoint. -/
  ho2M : MemI (boxMid b.o20 b.o21) s3.o2M
  /-- Interval enclosure of the `tau`-coordinate midpoint. -/
  htM : MemI (boxMid b.t0 b.t1) s3.tM
  /-- Radius bound on `pairSab u` around its midpoint. -/
  hda : |pairSab u - boxMid b.a0 b.a1| ≤ valI s3.daHi ∧ 0 ≤ s3.daHi
  /-- Radius bound on `pairScd u` around its midpoint. -/
  hdb : |pairScd u - boxMid b.b0 b.b1| ≤ valI s3.dbHi ∧ 0 ≤ s3.dbHi
  /-- Radius bound on `pairRb u` around its midpoint. -/
  hdr : |pairRb u - boxMid b.r0 b.r1| ≤ valI s3.drHi ∧ 0 ≤ s3.drHi
  /-- Radius bound on `pairO1 u` around its midpoint. -/
  hdo1 : |pairO1 u - boxMid b.o10 b.o11| ≤ valI s3.do1Hi ∧ 0 ≤ s3.do1Hi
  /-- Radius bound on `pairO2 u` around its midpoint. -/
  hdo2 : |pairO2 u - boxMid b.o20 b.o21| ≤ valI s3.do2Hi ∧ 0 ≤ s3.do2Hi
  /-- Radius bound on `pairTau u` around its midpoint. -/
  hdt : |pairTau u - boxMid b.t0 b.t1| ≤ valI s3.dtHi ∧ 0 ≤ s3.dtHi
  /-- Interval enclosure of `(1 + a_m) / 2`. -/
  hvxM : MemI ((1 + boxMid b.a0 b.a1) / 2) s3.vxM
  /-- Interval enclosure of `(1 + b_m) / 2`. -/
  hvyM : MemI ((1 + boxMid b.b0 b.b1) / 2) s3.vyM
  /-- Interval enclosure of `boxMidD b`. -/
  hdM : MemI (boxMidD b) s3.dM
  /-- Witnessed secant bound on `1 / √D` and tangent bound on `1 / (D * √D)`. -/
  hsec : ∃ cInv_r invM_r gM_r gSl_r : ℝ,
    0 ≤ cInv_r ∧ MemI cInv_r s3.cInv ∧ MemI invM_r s3.invM ∧
    0 ≤ gM_r ∧ MemI gM_r s3.gM ∧ MemI gSl_r s3.gSl ∧
    1 / √(pairD u) ≤ invM_r - cInv_r * (pairD u - boxMidD b) ∧
    |cInv_r * (pairD u - boxMidD b)| ≤ valI s3.dLMax ∧
    gM_r - gSl_r * (pairD u - boxMidD b) ≤ 1 / (pairD u * √(pairD u)) ∧
    |1 / (pairD u * √(pairD u)) - gM_r| ≤ valI s3.gVarMax

omit [BorelSpace E] in
theorem planarStage3_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {s1 : Cert.PlanarS1}
    {s3 : Cert.PlanarS3} (hs3 : Cert.planarStage3 b st s1 = some s3)
    {u : Fin 4 → E} (hm : MemBox u b) (hv1 : PlanarS1Valid u b st s1) :
    PlanarS3Valid u b s3 := by
  -- Step 1: Unpack `planarStage3`, `planarMid`, and `planarStage3b`.
  unfold Cert.planarStage3 at hs3
  split at hs3
  · cases hs3
  rename_i pm hpm
  split at hs3
  · cases hs3
  rename_i sb hsb
  simp only [bindIval_eq, bindInt_eq] at hs3
  split_ifs at hs3 with gsm5 hgM_neg hsR3
  simp only [Option.some.injEq] at hs3
  subst hs3
  unfold Cert.planarMid Cert.planarMidCoords at hpm
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq] at hpm
  subst hpm
  rcases sb with ⟨vxM, vyM, dM, cInv, invM, dLMax⟩
  unfold Cert.planarStage3b at hsb
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.PlanarS3b.mk.injEq] at hsb
  obtain ⟨hvxM_eq, hvyM_eq, hdM_eq, hcInv_eq, hinvM_eq, hdLMax_eq⟩ := hsb
  rw [Bool.not_eq_true, ible_false_iff] at gsm5 hsR3
  rw [Bool.not_eq_true, iblt_false_iff] at hgM_neg
  -- Step 2: Midpoint enclosures and secant upper bound on `1 / √(pairD u)`.
  obtain ⟨haM, hda, hda_nn⟩ := boxMid_mem_and_rad hm.sab
  obtain ⟨hbM, hdb, hdb_nn⟩ := boxMid_mem_and_rad hm.scd
  obtain ⟨hrM, hdr, hdr_nn⟩ := boxMid_mem_and_rad hm.rb
  obtain ⟨ho1M, hdo1, hdo1_nn⟩ := boxMid_mem_and_rad hm.o1
  obtain ⟨ho2M, hdo2, hdo2_nn⟩ := boxMid_mem_and_rad hm.o2
  obtain ⟨htM, hdt, hdt_nn⟩ := boxMid_mem_and_rad hm.tau
  have hvxM : MemI ((1 + boxMid b.a0 b.a1) / 2) vxM := hvxM_eq ▸ by memI_auto
  have hvyM : MemI ((1 + boxMid b.b0 b.b1) / 2) vyM := hvyM_eq ▸ by memI_auto
  have hdM : MemI (boxMidD b) dM := hdM_eq ▸ by memI_auto
  have hden_sec_pos := mul_pos (mul_pos hv1.hslo hv1.hshi) (add_pos hv1.hslo hv1.hshi)
  set cInvI := Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale)
    (Cert.ivMul (Cert.ivMul (Cert.ivConst st.slo) (Cert.ivConst st.shi))
      (Cert.ivAdd (Cert.ivConst st.slo) (Cert.ivConst st.shi)))).lo
  have hcInv_m : MemI (valI cInvI) cInv := hcInv_eq ▸ memI_const cInvI
  obtain ⟨hcInv_nn, hcInv_le⟩ :
      0 ≤ valI cInvI ∧ valI cInvI ≤ 1 / (valI st.slo * valI st.shi * (valI st.slo + valI st.shi)) :=
    valI_imax_zero_divPos_one_le hden_sec_pos (by memI_auto)
  set invM_r := 1 / valI st.slo - valI cInvI * (boxMidD b - valI s1.dIv.lo)
  have hinvM_m : MemI invM_r invM := hinvM_eq ▸ by memI_auto [hv1.hslo_i]
  have hsec_ineq : 1 / √(pairD u) ≤ invM_r - valI cInvI * (pairD u - boxMidD b) :=
    (inv_sqrt_le_secant hv1.hslo hv1.hslo_sq hv1.hd_m.lo_le hv1.hshi_sD hcInv_nn hcInv_le).trans_eq
      (by dsimp only [invM_r]; ring)
  have hdLMax_le : |valI cInvI * (pairD u - boxMidD b)| ≤ valI dLMax :=
    (by rw [abs_mul, abs_of_nonneg hcInv_nn] : _ = valI cInvI * |pairD u - boxMidD b|).trans_le
      (hdLMax_eq ▸ (by memI_auto [hv1.hd_m] : MemI (valI cInvI * |pairD u - boxMidD b|) _).le_hi)
  -- Step 3: Tangent lower bound on `1 / (pairD u * √(pairD u))` and variation bound `gVarMax`.
  set sm5Iv := Cert.ivMul (Cert.ivMul (Cert.ivSq (Cert.ivConst st.sm))
    (Cert.ivSq (Cert.ivConst st.sm))) (Cert.ivConst st.sm)
  have hsm5_m : MemI ((valI st.sm) ^ 5) sm5Iv :=
    (by ring : ((valI st.sm) ^ 2 * (valI st.sm) ^ 2) * valI st.sm = (valI st.sm) ^ 5) ▸
      by memI_auto
  set inv2sm5I := Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale)
    (Cert.ivScaleInt 2 sm5Iv)).lo
  obtain ⟨hinv2_nn, hinv2_le⟩ :
      0 ≤ valI inv2sm5I ∧ valI inv2sm5I ≤ 1 / (2 * (valI st.sm) ^ 5) :=
    valI_imax_zero_divPos_one_le (mul_pos two_pos (pow_pos hv1.hsm 5)) (by memI_auto)
  set gM_r := valI inv2sm5I * (5 * (valI st.sm) ^ 2 - 3 * boxMidD b)
  set gSl_r := 3 * valI inv2sm5I
  have hgM_m := memI_mul (memI_const inv2sm5I)
    (memI_sub (memI_ofNat_mul 5 (memI_sq (memI_const st.sm))) (memI_ofNat_mul 3 hdM))
  have hgM_nn : 0 ≤ gM_r := (valI_nonneg hgM_neg).trans hgM_m.lo_le
  have htan_ineq : gM_r - gSl_r * (pairD u - boxMidD b) ≤ 1 / (pairD u * √(pairD u)) :=
    (by dsimp only [gM_r, gSl_r]; ring : _ = _).trans_le
      (inv_D_sqrt_ge_tangent hv1.hD_pos hv1.hsm hv1.h35 hinv2_nn hinv2_le)
  have hsRange_m : MemI (√(pairD u)) ⟨st.slo, st.shi⟩ := ⟨hv1.hslo_sD, hv1.hshi_sD⟩
  have hsRange3_m : MemI (pairD u * √(pairD u)) _ :=
    sq_sqrt hv1.hD_pos.le ▸ memI_mul (memI_sq hsRange_m) hsRange_m
  have hgVar_m := memI_abs (memI_sub (memI_divPos memI_one hsRange3_m hsR3) hgM_m)
  exact ⟨haM, hbM, hrM, ho1M, ho2M, htM, ⟨hda, hda_nn⟩, ⟨hdb, hdb_nn⟩, ⟨hdr, hdr_nn⟩,
    ⟨hdo1, hdo1_nn⟩, ⟨hdo2, hdo2_nn⟩, ⟨hdt, hdt_nn⟩, hvxM, hvyM, hdM,
    ⟨valI cInvI, invM_r, gM_r, gSl_r, hcInv_nn, hcInv_m, hinvM_m,
      hgM_nn, hgM_m, by memI_auto, hsec_ineq, hdLMax_le, htan_ineq, hgVar_m.le_hi⟩⟩

/-! ### Exterior and interior planar model soundness -/

/-- Leading star-plus-cross `arccos` sum appearing in every planar upper-bound model. -/
noncomputable abbrev planarAngleSum (u : Fin 4 → E) : ℝ :=
  (arccos ⟪u 0, u 1⟫ + arccos ⟪u 2, u 3⟫) / (2 * π) +
    (arccos ⟪u 0, u 2⟫ + arccos ⟪u 1, u 3⟫ + arccos ⟪u 0, u 3⟫ + arccos ⟪u 1, u 2⟫) / (4 * π)

/-- Residual Gaussian expectation weight appearing in the planar upper-bound model. -/
noncomputable abbrev planarWeight (u : Fin 4 → E) (st : Cert.PlanarStep) : ℝ :=
  valI st.expectation.upper * √(pairK00 u * pairK11 u) / (4 * π * √(pairD u))

/-- Semantic postcondition of `Cert.planarStageModel` (shared by exterior and interior branches). -/
structure PlanarModelValid (u : Fin 4 → E) (b : Cert.BoxI) (st : Cert.PlanarStep)
    (md : Cert.PlanarModel) : Prop where
  /-- Witnessed linear and quadratic model coefficients bounding `pairCost u 0`. -/
  hm : ∃ bK0_m bK1_m bK0_sl bK1_sl cEx_sl1 cEx_sl2 cEx_curv : ℝ,
    0 ≤ bK0_m ∧ MemI bK0_m md.bK0M ∧
    0 ≤ bK1_m ∧ MemI bK1_m md.bK1M ∧
    0 ≤ valI md.cExM.hi ∧
    MemI bK0_sl md.bK0Sl ∧ MemI bK1_sl md.bK1Sl ∧
    MemI cEx_sl1 md.cExSl1 ∧ MemI cEx_sl2 md.cExSl2 ∧
    0 ≤ cEx_curv ∧ MemI cEx_curv md.cExCurv ∧
    pairCost u 0 ≤
      planarAngleSum u +
      (bK0_m * pairK00 u + bK1_m * pairK11 u +
          valI md.cExM.hi * (valI st.expectation.upper * √(pairK00 u * pairK11 u))) /
        (4 * π * √(pairD u)) +
      (bK0_sl + cEx_sl2 * planarWeight u st) * (pairO2 u - boxMid b.o20 b.o21) +
      (bK1_sl + cEx_sl1 * planarWeight u st) * (pairO1 u - boxMid b.o10 b.o11) +
      cEx_curv * planarWeight u st * ((pairO1 u - boxMid b.o10 b.o11) ^ 2 +
        (pairO2 u - boxMid b.o20 b.o21) ^ 2) +
      valI md.bK0Rem + valI md.bK1Rem

/-- Symmetric midpoint-slope and remainder split for `valI cI * o * K / (4 * π * √D)` used for both
marginals in `planarModelOut_sound`. -/
private theorem bK_linear_split {slo shi cI radI mK vK remI : ℤ} {kIv slIv : Cert.Ival}
    {sD o o_m K : ℝ}
    (hslo_i : 0 < slo) (hsRange_m : MemI sD ⟨slo, shi⟩)
    (hc : 0 ≤ valI cI) (ho : |o - o_m| ≤ valI radI) (hK : MemI K kIv)
    (hmK : ((Cert.ivDivPos kIv ⟨slo, shi⟩).lo + (Cert.ivDivPos kIv ⟨slo, shi⟩).hi) / 2 = mK)
    (hvK : Cert.cdiv ((Cert.ivDivPos kIv ⟨slo, shi⟩).hi -
      (Cert.ivDivPos kIv ⟨slo, shi⟩).lo) 2 = vK)
    (hsl : Cert.ivDivPos (Cert.ivMul (Cert.ivConst cI) (Cert.ivConst mK)) Cert.ivFourPi = slIv)
    (hrem : (Cert.ivDivPos (Cert.ivMul (Cert.ivMul (Cert.ivConst cI) (Cert.ivConst vK))
      (Cert.ivConst radI)) Cert.ivFourPi).hi = remI) :
    MemI (valI cI * valI mK / (4 * π)) slIv ∧
    valI cI * o * K / (4 * π * sD) ≤
      (valI cI * o_m) * K / (4 * π * sD) +
      (valI cI * valI mK / (4 * π)) * (o - o_m) + valI remI := by
  have hk_rad : |K / sD - valI mK| ≤ valI vK :=
    hmK ▸ hvK ▸ (ival_mid_rad (memI_divPos hK hsRange_m hslo_i)).1
  have hid : valI cI * o * K / (4 * π * sD) =
      (valI cI * o_m) * K / (4 * π * sD) +
      (valI cI * valI mK / (4 * π)) * (o - o_m) +
      valI cI * (o - o_m) * (K / sD - valI mK) / (4 * π) := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hnum : valI cI * (o - o_m) * (K / sD - valI mK) ≤ valI cI * valI vK * valI radI := calc
    _ ≤ |valI cI * (o - o_m) * (K / sD - valI mK)| := le_abs_self _
    _ = valI cI * |K / sD - valI mK| * |o - o_m| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hc]
      ring
    _ ≤ valI cI * valI vK * valI radI := by
      have : 0 ≤ valI vK := (abs_nonneg _).trans hk_rad
      gcongr
  have hrem_le : valI cI * (o - o_m) * (K / sD - valI mK) / (4 * π) ≤ valI remI :=
    hrem ▸ (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (by memI_auto : MemI (valI cI * valI vK * valI radI / (4 * π)) _).le_hi
  exact ⟨hsl ▸ by memI_auto, by linarith only [hid, hrem_le]⟩

private theorem planarModelOut_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel}
    (hmd : Cert.planarModelOut b st s1 s2 s3 = some md)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2) (hv3 : PlanarS3Valid u b s3) :
    PlanarModelValid u b st md := by
  -- Step 1: Unpack `planarModelOut`, `planarModelOut1`, and `planarModelOut2`.
  unfold Cert.planarModelOut at hmd
  split at hmd
  · cases hmd
  rename_i m1 hm1
  split at hmd
  · cases hmd
  rename_i m2 hm2
  simp only [bindIval_eq, Option.some.injEq] at hmd
  subst hmd
  rcases m1 with ⟨bK0M, bK1M, mK0, vK0, mK1, vK1⟩
  unfold Cert.planarModelOut1 at hm1
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq, Cert.ModelOut1.mk.injEq] at hm1
  obtain ⟨hbK0M, hbK1M, hmK0, hvK0, hmK1, hvK1⟩ := hm1
  rcases m2 with ⟨bK0Sl, bK1Sl, bK0Rem, bK1Rem, cXsqHi, cO12Hi⟩
  unfold Cert.planarModelOut2 at hm2
  simp only [bindIval_eq, bindInt_eq] at hm2
  split_ifs at hm2 with gdSq
  simp only [Option.some.injEq, Cert.ModelOut2.mk.injEq] at hm2
  obtain ⟨hbK0Sl, hbK1Sl, hbK0Rem, hbK1Rem, hcXsqHi, hcO12Hi⟩ := hm2
  rw [Bool.not_eq_true, ible_false_iff] at gdSq
  -- Step 2: Apply the symmetric linear/remainder split to both marginals `bK0` and `bK1`.
  have mid_nonneg {lo hi : ℤ} (hlo : 0 ≤ lo) (h : lo ≤ hi) : 0 ≤ boxMid lo hi :=
    div_nonneg (valI_nonneg (by omega)) zero_le_two
  obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hv1.hD_pos
  have hD_pos := hv1.hD_pos
  have hcex := hv1.hcex
  have hsRange_m : MemI (√(pairD u)) ⟨st.slo, st.shi⟩ := ⟨hv1.hslo_sD, hv1.hshi_sD⟩
  obtain ⟨hbK0_sl_m, hbK0_le⟩ := bK_linear_split hv1.hslo_i hsRange_m
    hv2.hcxU_hi_nn hv3.hdo2.1 hv1.hk00_m hmK0 hvK0 hbK0Sl hbK0Rem
  obtain ⟨hbK1_sl_m, hbK1_le⟩ := bK_linear_split hv1.hslo_i hsRange_m
    hv2.hceU_hi_nn hv3.hdo1.1 hv1.hk11_m hmK1 hvK1 hbK1Sl hbK1Rem
  -- Step 3: Derive the quadratic upper bound and midpoint expansion on `pairCAB`.
  have hdSq_m : MemI (pairD u ^ 2) (Cert.ivSq s1.dIv) := by memI_auto [hv1.hd_m]
  have hcXsq_hi : 4 / ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) * pairRb u ^ 2 / pairD u ^ 2 ≤
      valI cXsqHi :=
    hcXsqHi ▸ (by memI_auto [hv2.hdenX12_m, hv2.hdenX12_pos, hm.rb] : MemI _ _).le_hi
  have hcO12_hi : pairVx u * pairVy u / pairD u ^ 2 /
        (((1 - pairX1 u) * (1 - pairX2 u)) * pairDetM u) ≤ valI cO12Hi :=
    hcO12Hi ▸ (by memI_auto [hv1.hvx_m, hv1.hvy_m, hv2.hdenO12_m, hv2.hdenO12_pos] : MemI _ _).le_hi
  have hdenX12_pos_r := lt_of_lt_of_le (valI_pos hv2.hdenX12_pos) hv2.hdenX12_m.lo_le
  have hdenO12_pos_r := lt_of_lt_of_le (valI_pos hv2.hdenO12_pos) hv2.hdenO12_m.lo_le
  have hvx_nn : 0 ≤ pairVx u := pairVx_nonneg hadm
  have hvy_nn : 0 ≤ pairVy u := pairVy_nonneg hadm
  have ho2_nn : 0 ≤ pairO2 u := ho1.trans ho12
  have hcXsq_nn : 0 ≤ valI cXsqHi := (by positivity : (0 : ℝ) ≤ _).trans hcXsq_hi
  have hcO12_nn : 0 ≤ valI cO12Hi := (by positivity : (0 : ℝ) ≤ _).trans hcO12_hi
  have hcAB_quad : pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) ≤
      4 + valI cXsqHi * (pairO1 u ^ 2 + pairO2 u ^ 2) +
        valI cO12Hi * (pairO1 u * pairO2 u) := by
    unfold pairCAB
    have ht1 : 4 / ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) ≤
        4 + 4 / ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) * pairRb u ^ 2 / pairD u ^ 2 *
          (pairO1 u ^ 2 + pairO2 u ^ 2) := by
      have hx_sq : pairX1 u ^ 2 + pairX2 u ^ 2 =
          pairRb u ^ 2 / pairD u ^ 2 * (pairO1 u ^ 2 + pairO2 u ^ 2) := by
        dsimp only [pairX1, pairX2, pairU1, pairU2]
        rw [← div_pow]
        ring
      refine (div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (pairX1 u * pairX2 u)] :
        4 ≤ 4 * ((1 - pairX1 u ^ 2) * (1 - pairX2 u ^ 2)) + 4 * (pairX1 u ^ 2 + pairX2 u ^ 2))
        hdenX12_pos_r.le).trans_eq ?_
      rw [add_div, mul_div_cancel_right₀ _ hdenX12_pos_r.ne', hx_sq]
      ring
    have ht2 : pairP u / ((1 - pairX1 u) * (1 - pairX2 u) * pairDetM u) =
        (pairVx u * pairVy u / pairD u ^ 2 / (((1 - pairX1 u) * (1 - pairX2 u)) * pairDetM u)) *
          (pairO1 u * pairO2 u) := by
      dsimp only [pairP, pairU1, pairU2]
      field_simp [hD_pos.ne', hdenO12_pos_r.ne']
    have h1 : _ ≤ 4 + valI cXsqHi * (pairO1 u ^ 2 + pairO2 u ^ 2) := ht1.trans (by gcongr)
    have h2 : _ ≤ valI cO12Hi * (pairO1 u * pairO2 u) := ht2.trans_le (by gcongr)
    linarith only [h1, h2]
  let o1_m := boxMid b.o10 b.o11
  let o2_m := boxMid b.o20 b.o21
  let cExM_r := 4 + (valI cXsqHi * (o1_m ^ 2 + o2_m ^ 2) + valI cO12Hi * (o1_m * o2_m))
  let cExSl1_r := 2 * (valI cXsqHi * o1_m) + valI cO12Hi * o2_m
  let cExSl2_r := 2 * (valI cXsqHi * o2_m) + valI cO12Hi * o1_m
  let cExCurv_r := valI cXsqHi + valI cO12Hi / 2
  let cExM_iv := Cert.ivAdd (Cert.ivConst (4 * Cert.certScale))
    (Cert.ivAdd
      (Cert.ivMul (Cert.ivConst cXsqHi) (Cert.ivAdd (Cert.ivSq s3.o1M) (Cert.ivSq s3.o2M)))
      (Cert.ivMul (Cert.ivConst cO12Hi) (Cert.ivMul s3.o1M s3.o2M)))
  have hcExM_iv : MemI cExM_r cExM_iv := by memI_auto [hv3.ho1M, hv3.ho2M]
  have hcAB_exp : 4 + valI cXsqHi * (pairO1 u ^ 2 + pairO2 u ^ 2) +
        valI cO12Hi * (pairO1 u * pairO2 u) ≤
      cExM_r + cExSl1_r * (pairO1 u - o1_m) + cExSl2_r * (pairO2 u - o2_m) +
        cExCurv_r * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2) := by
    rw [← sub_nonneg]
    refine le_trans (by positivity : 0 ≤ valI cO12Hi / 2 *
        ((pairO1 u - o1_m) - (pairO2 u - o2_m)) ^ 2) (le_of_eq ?_)
    dsimp only [cExM_r, cExSl1_r, cExSl2_r, cExCurv_r]
    ring
  -- Step 4: Assemble the exterior planar bound `pairCost_zero_le_planar_out`.
  have hout := pairCost_zero_le_planar_out hadm.1 ho1 ho2_nn hv1.hrb_pos hv1.hcex
    hv1.hD_pos hv2.hx1_lt hv2.hx2_lt hv1.hvxy hv2.hdetM_pos hv1.hcorr
  dsimp only at hout
  have ho1M_nn := mid_nonneg hv1.ho10 hm.o1.lo_le_hi
  have ho2M_nn := mid_nonneg hv1.ho20 hm.o2.lo_le_hi
  have hcxU_nn := hv2.hcxU_hi_nn
  have hceU_nn := hv2.hceU_hi_nn
  refine ⟨⟨valI s2.cxU.hi * o2_m, valI s2.ceU.hi * o1_m, _, _, cExSl1_r, cExSl2_r, cExCurv_r,
    by positivity, hbK0M ▸ by memI_auto [hv3.ho2M], by positivity, hbK1M ▸ by memI_auto [hv3.ho1M],
    (by positivity : 0 ≤ cExM_r).trans hcExM_iv.le_hi,
    hbK0_sl_m, hbK1_sl_m,
    by memI_auto [hv3.ho1M, hv3.ho2M], by memI_auto [hv3.ho1M, hv3.ho2M],
    by positivity, by memI_auto, ?_⟩⟩
  have hstep : pairCost u 0 ≤ planarAngleSum u +
      (valI s2.cxU.hi * pairO2 u * pairK00 u + valI s2.ceU.hi * pairO1 u * pairK11 u +
        (valI cExM_iv.hi + cExSl1_r * (pairO1 u - o1_m) + cExSl2_r * (pairO2 u - o2_m) +
          cExCurv_r * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2)) *
          (valI st.expectation.upper * √(pairK00 u * pairK11 u))) /
        (4 * π * √(pairD u)) := by
    refine hout.trans ?_
    gcongr
    · exact hv2.hcx_le
    · exact hv2.hce_le
    · linarith only [hcAB_quad, hcAB_exp, hcExM_iv.le_hi]
  have hsplit : (valI s2.cxU.hi * pairO2 u * pairK00 u + valI s2.ceU.hi * pairO1 u * pairK11 u +
        (valI cExM_iv.hi + cExSl1_r * (pairO1 u - o1_m) + cExSl2_r * (pairO2 u - o2_m) +
          cExCurv_r * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2)) *
          (valI st.expectation.upper * √(pairK00 u * pairK11 u))) / (4 * π * √(pairD u)) =
      valI s2.cxU.hi * pairO2 u * pairK00 u / (4 * π * √(pairD u)) +
      valI s2.ceU.hi * pairO1 u * pairK11 u / (4 * π * √(pairD u)) +
      valI cExM_iv.hi * (valI st.expectation.upper * √(pairK00 u * pairK11 u)) /
        (4 * π * √(pairD u)) +
      cExSl1_r * planarWeight u st * (pairO1 u - o1_m) +
      cExSl2_r * planarWeight u st * (pairO2 u - o2_m) +
      cExCurv_r * planarWeight u st * ((pairO1 u - o1_m) ^ 2 + (pairO2 u - o2_m) ^ 2) := by
    dsimp only [planarWeight]
    ring
  rw [add_div, add_div]
  dsimp only [o1_m, o2_m] at hstep hsplit hbK0_le hbK1_le
  linarith only [hstep, hsplit, hbK0_le, hbK1_le]

private structure ModelIn1Valid (u : Fin 4 → E) (invSdetK : Int)
    (mi1 : Cert.ModelIn1) : Prop where
  detM2_lo_pos : 0 < mi1.detM2.lo
  detM2_pos : 0 < pairDetM2 u
  detM2_mem : MemI (pairDetM2 u) mi1.detM2
  detK_pos : 0 < pairDetK u
  invSdetK_ge : 1 / √(pairDetK u) ≤ valI invSdetK
  qpQm_lo_pos : 0 < mi1.qpQm.lo
  cxe_ge_four : 4 ≤ pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u)
  cxe_le : pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) ≤ valI mi1.cExMHi
  exists_qpQm_lb : ∃ qpQm_lb : ℝ, 0 < qpQm_lb ∧ MemI qpQm_lb mi1.qpQm ∧
    qpQm_lb ≤ pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) *
      pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u)

omit [BorelSpace E] in
private theorem planarModelIn1_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {invSdetK : Int}
    {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {mi1 : Cert.ModelIn1}
    (hmi1 : Cert.planarModelIn1 b invSdetK s1 s2 = some mi1)
    {u : Fin 4 → E} (ho1 : 0 ≤ pairO1 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2) :
    ModelIn1Valid u invSdetK mi1 := by
  -- Step 1: Unpack `planarModelIn1` guards and establish positivity of `pairDetM2 u`, `pairDetK u`.
  unfold Cert.planarModelIn1 at hmi1
  simp only [bindIval_eq, bindInt_eq] at hmi1
  split_ifs at hmi1 with g1 g2 g3
  injection hmi1 with hmi1_eq
  subst hmi1_eq
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, ible_false_iff,
    iblt_false_iff] at g1 g2 g3
  obtain ⟨⟨hdetM2_i, hdetK_i⟩, hinvS_i⟩ := g1
  have hu1_nn : 0 ≤ pairU1 u := div_nonneg ho1 hv1.hD_pos.le
  have hx1_nn : 0 ≤ pairX1 u := mul_nonneg hu1_nn hv1.hrb_pos.le
  have h1mx1 : 0 < 1 - pairX1 u := by linarith only [hv2.hx1_lt]
  have h1px1 : 0 < 1 + pairX1 u := by linarith only [hx1_nn]
  have hdetM2_m : MemI (pairDetM2 u) _ := pairDetM_sub_pairP u ▸ memI_sub hv2.hdetM_m hv2.hp_m
  have hdetM2_pos := lt_of_lt_of_le (valI_pos hdetM2_i) hdetM2_m.lo_le
  have hdetK_m : MemI (pairDetK u) _ :=
    sq_abs (pairK01 u) ▸ memI_sub hv1.hkk_m (memI_sq hv1.hk01_m)
  have hdetK_pos := lt_of_lt_of_le (valI_pos hdetK_i) hdetK_m.lo_le
  have hinvS_pos := valI_pos hinvS_i
  have hinvS_ge : 1 / √(pairDetK u) ≤ valI invSdetK := by
    have h1_le : (1 : ℝ) ≤ (valI invSdetK) ^ 2 * pairDetK u :=
      valI_certScale ▸ (valI_mono g2).trans (memI_mul (memI_sq (memI_const invSdetK)) hdetK_m).lo_le
    rw [div_le_iff₀ (by positivity)]
    have hsq : (valI invSdetK * √(pairDetK u)) ^ 2 = (valI invSdetK) ^ 2 * pairDetK u := by
      rw [mul_pow, sq_sqrt hdetK_pos.le]
    nlinarith only [h1_le, hsq, show 0 ≤ valI invSdetK * √(pairDetK u) by positivity]
  -- Step 2: Lower bound `pairQp * pairQm` and prove `4 ≤ pairCxe`.
  have hu1D : pairU1 u * pairD u = pairO1 u := div_mul_cancel₀ _ hv1.hD_pos.ne'
  set s_plus := pairU2 u ^ 2 * (pairRb u + pairO1 u) ^ 2
  set s_minus := pairU2 u ^ 2 * (pairRb u - pairO1 u) ^ 2
  set Qp := pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u)
  set Qm := pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u)
  have hQp_def : Qp = (1 + pairX1 u) ^ 2 - s_minus :=
    congrArg (fun t => (1 + pairX1 u) ^ 2 - pairU2 u ^ 2 * (pairRb u - t) ^ 2) hu1D
  have hQm_def : Qm = (1 - pairX1 u) ^ 2 - s_plus :=
    congrArg (fun t => (1 - pairX1 u) ^ 2 - pairU2 u ^ 2 * (pairRb u + t) ^ 2) hu1D
  have hs_le : s_minus ≤ s_plus :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hv1.hrb_pos, ho1]) (sq_nonneg _)
  have hs2Iv_m := memI_mul (memI_sq hv2.hu2_m) (memI_sq (memI_add hm.rb hm.o1))
  have hqp_m := memI_sub (memI_sq hv2.homx1_m) hs2Iv_m
  have hQm_pos : 0 < Qm := hQm_def ▸ lt_of_lt_of_le (valI_pos g3.1) hqp_m.lo_le
  have hQp_pos : 0 < Qp := by
    refine lt_of_lt_of_le hQm_pos ?_
    rw [hQp_def, hQm_def]
    nlinarith only [hs_le, hx1_nn]
  set qpQm_lb := (1 - pairX1 u ^ 2) ^ 2 - 2 * ((1 + pairX1 u ^ 2) * s_plus)
  have hqpQm_m := memI_sub (memI_sq hv2.homx1sq_m)
    (memI_ofNat_mul 2 (memI_mul (memI_add memI_one (memI_sq hv2.hx1_m)) hs2Iv_m))
  have hqpQm_lb_pos := lt_of_lt_of_le (valI_pos g3.2) hqpQm_m.lo_le
  have hqpQm_le : qpQm_lb ≤ Qp * Qm := by
    have : 0 ≤ s_plus - s_minus := sub_nonneg.mpr hs_le
    have hnn : 0 ≤ (1 - pairX1 u) ^ 2 * (s_plus - s_minus) + s_minus * s_plus := by
      dsimp only [s_minus, s_plus]
      positivity
    rw [← sub_nonneg]
    refine hnn.trans_eq ?_
    rw [hQp_def, hQm_def]
    dsimp only [qpQm_lb]
    ring
  have hcxe_ge4 : 4 ≤ pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) := by
    have hterm {a s : ℝ} (ha : 0 < a) (hden : 0 < a ^ 2 - s) (hs : 0 ≤ s) :
        2 / a ≤ 2 * a / (a ^ 2 - s) := by
      rw [div_le_div_iff₀ ha hden]
      nlinarith
    have h1 := hterm h1px1 (hQp_def ▸ hQp_pos) (by positivity : 0 ≤ s_minus)
    have h2 := hterm h1mx1 (hQm_def ▸ hQm_pos) (by positivity : 0 ≤ s_plus)
    have h4 : 4 ≤ 2 / (1 + pairX1 u) + 2 / (1 - pairX1 u) := by
      rw [div_add_div _ _ h1px1.ne' h1mx1.ne', le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (pairX1 u)]
    change 4 ≤ 2 * (1 + pairX1 u) / Qp + 2 * (1 - pairX1 u) / Qm
    rw [hQp_def, hQm_def]
    linarith only [h1, h2, h4]
  -- Step 3: Upper bound `pairCxe` using `s_minus ≥ u2 ^ 2 * max 0 (rb - o11) ^ 2`.
  set rbo1_iv := Cert.ivMax (Cert.ivConst 0) (Cert.ivSub ⟨b.r0, b.r1⟩ (Cert.ivConst b.o11))
  have hs_minus_ge : valI (Cert.ivSq s2.u2).lo * valI (Cert.ivSq rbo1_iv).lo ≤ s_minus := by
    have hmax_le : max 0 (pairRb u - valI b.o11) ≤ |pairRb u - pairO1 u| :=
      max_le (abs_nonneg _)
        ((by linarith only [hm.o1.le_hi] : pairRb u - valI b.o11 ≤ pairRb u - pairO1 u).trans
          (le_abs_self _))
    have h2 : valI (Cert.ivSq rbo1_iv).lo ≤ (pairRb u - pairO1 u) ^ 2 :=
      (by memI_auto [hm.rb] :
          MemI (max 0 (pairRb u - valI b.o11) ^ 2) (Cert.ivSq rbo1_iv)).lo_le.trans
        ((pow_le_pow_left₀ (le_max_left _ _) hmax_le 2).trans_eq (sq_abs _))
    have := valI_nonneg (ivSq_lo_nonneg rbo1_iv)
    dsimp only [s_minus]
    gcongr
    exact (memI_sq hv2.hu2_m).lo_le
  have hcxe_div_m := memI_divPos
    (memI_sub (memI_ofNat_mul 4 hv2.homx1sq_m)
      (memI_ofNat_mul 4 (memI_mul (memI_const (Cert.ivSq s2.u2).lo)
        (memI_const (Cert.ivSq rbo1_iv).lo))))
    hqpQm_m g3.2
  have hcxe_real_le : pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) ≤
      (4 * (1 - pairX1 u ^ 2) - 4 * (valI (Cert.ivSq s2.u2).lo * valI (Cert.ivSq rbo1_iv).lo)) /
        qpQm_lb := by
    have hnum_eq : pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u) =
        (2 * (1 + pairX1 u) * Qm + 2 * (1 - pairX1 u) * Qp) / (Qp * Qm) := by
      change 2 * (1 + pairX1 u) / Qp + 2 * (1 - pairX1 u) / Qm = _
      rw [div_add_div _ _ hQp_pos.ne' hQm_pos.ne']
      ring
    have hnum_le : 2 * (1 + pairX1 u) * Qm + 2 * (1 - pairX1 u) * Qp ≤
        4 * (1 - pairX1 u ^ 2) -
          4 * (valI (Cert.ivSq s2.u2).lo * valI (Cert.ivSq rbo1_iv).lo) := by
      have hid : 2 * (1 + pairX1 u) * Qm + 2 * (1 - pairX1 u) * Qp =
          4 * (1 - pairX1 u ^ 2) - 4 * s_minus - 2 * (1 + pairX1 u) * (s_plus - s_minus) := by
        rw [hQp_def, hQm_def]
        ring
      nlinarith only [hid, hs_minus_ge, hs_le, h1px1]
    have : 0 ≤ 4 * (1 - pairX1 u ^ 2) -
        4 * (valI (Cert.ivSq s2.u2).lo * valI (Cert.ivSq rbo1_iv).lo) :=
      (by positivity : (0 : ℝ) ≤ _).trans hnum_le
    rw [hnum_eq]
    gcongr
  exact ⟨hdetM2_i, hdetM2_pos, hdetM2_m, hdetK_pos, hinvS_ge,
    g3.2, hcxe_ge4, hcxe_real_le.trans hcxe_div_m.le_hi,
    ⟨qpQm_lb, hqpQm_lb_pos, hqpQm_m, hqpQm_le⟩⟩

omit [BorelSpace E] in
/-- Unified interval upper bound on one interior-model marginal coefficient (`bK0` or `bK1`). -/
private theorem planarModelIn_marginal_bound {u : Fin 4 → E} {b : Cert.BoxI} {st : Cert.PlanarStep}
    {invSdetK : Int} {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {mi1 : Cert.ModelIn1}
    {cabM4 : Cert.Ival}
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2)
    (hv_mi1 : ModelIn1Valid u invSdetK mi1) (hm_rb : MemI (pairRb u) ⟨b.r0, b.r1⟩)
    (hu1_nn : 0 ≤ pairU1 u) (hu2_nn : 0 ≤ pairU2 u)
    (hcabM4_m : MemI (max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) - 4)) cabM4)
    {v u_s omx K cx_a cx_b ac : ℝ}
    {vIv uIv omxIv kIv acIv kIv' cxaIv cxbIv : Cert.Ival}
    (hv_m : MemI v vIv) (hu_m : MemI u_s uIv) (homx_m : MemI omx omxIv)
    (hK_m : MemI K kIv) (hcxa_m : MemI cx_a cxaIv) (hcxb_m : MemI cx_b cxbIv)
    (hv_nn : 0 ≤ v) (hu_nn : 0 ≤ u_s) (homx_nn : 0 ≤ omx) (hK_nn : 0 ≤ K)
    (hcxa_nn : 0 ≤ cx_a) (hcxb_nn : 0 ≤ cx_b)
    (hac_iv : Cert.ivDivPos (Cert.ivScaleInt 4
      (Cert.ivMul (Cert.ivMul (Cert.ivMul s2.u1 s2.u2) (Cert.ivMul ⟨b.r0, b.r1⟩ vIv))
        (Cert.ivAdd (Cert.ivConst Cert.certScale) (Cert.ivMul (Cert.ivSq uIv) s1.dIv))))
      mi1.qpQm = acIv)
    (hk_iv : Cert.ivDivPos (Cert.ivMul (Cert.ivMul uIv vIv) omxIv) mi1.detM2 = kIv')
    (hac : ac = 4 * |pairU1 u| * |pairU2 u| * pairRb u * v * (1 + u_s ^ 2 * pairD u) /
      (pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) *
        pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u))) :
    0 ≤ valI (Cert.ivAdd acIv (Cert.ivMul
      (Cert.ivAdd cxaIv (Cert.ivAdd (Cert.ivMul cabM4 kIv') (Cert.ivMul cxbIv (Cert.ivSq kIv'))))
      (Cert.ivMul (Cert.ivDivPos (Cert.ivScaleInt 4 (Cert.ivMul kIv' kIv)) Cert.ivPi)
        (Cert.ivConst invSdetK)))).hi ∧
    ac + (cx_a + max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) -
        pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) * (u_s * v * omx / pairDetM2 u) +
        cx_b * (u_s * v * omx / pairDetM2 u) ^ 2) *
      (4 * (u_s * v * omx / pairDetM2 u) * K / (π * √(pairDetK u))) ≤
    valI (Cert.ivAdd acIv (Cert.ivMul
      (Cert.ivAdd cxaIv (Cert.ivAdd (Cert.ivMul cabM4 kIv') (Cert.ivMul cxbIv (Cert.ivSq kIv'))))
      (Cert.ivMul (Cert.ivDivPos (Cert.ivScaleInt 4 (Cert.ivMul kIv' kIv)) Cert.ivPi)
        (Cert.ivConst invSdetK)))).hi := by
  obtain ⟨qpQm_lb, hqpQm_lb_pos, hqpQm_m, hqpQm_le⟩ := hv_mi1.exists_qpQm_lb
  have hrb_pos := hv1.hrb_pos
  have hD_pos := hv1.hD_pos
  have hdetM2_pos := hv_mi1.detM2_pos
  have hqpQm_prod_pos := hqpQm_lb_pos.trans_le hqpQm_le
  set k := u_s * v * omx / pairDetM2 u
  set tcIv := Cert.ivAdd cxaIv (Cert.ivAdd (Cert.ivMul cabM4 kIv')
    (Cert.ivMul cxbIv (Cert.ivSq kIv')))
  set facIv := Cert.ivMul (Cert.ivDivPos (Cert.ivScaleInt 4 (Cert.ivMul kIv' kIv)) Cert.ivPi)
    (Cert.ivConst invSdetK)
  have hk_nn : 0 ≤ k := by positivity
  have hac_eq : ac = 4 * ((pairU1 u * pairU2 u) * (pairRb u * v) *
      (1 + u_s ^ 2 * pairD u)) /
      (pairQp (pairU1 u) (pairU2 u) (pairRb u) (pairD u) *
        pairQm (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) := by
    rw [hac, abs_of_nonneg hu1_nn, abs_of_nonneg hu2_nn]
    ring
  have hac_nn : 0 ≤ ac := by
    rw [hac_eq]
    positivity
  have hac_le : ac ≤ (4 * ((pairU1 u * pairU2 u) * (pairRb u * v) *
      (1 + u_s ^ 2 * pairD u))) / qpQm_lb := by
    rw [hac_eq]
    gcongr
  have htc_le : cx_a + max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) -
        pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) * k + cx_b * k ^ 2 ≤
      cx_a + (max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) - 4) * k +
        cx_b * k ^ 2) := by
    rw [add_assoc]
    gcongr
    linarith only [hv_mi1.cxe_ge_four]
  have hfac_le : 4 * k * K / (π * √(pairDetK u)) ≤ 4 * (k * K) / π * valI invSdetK := by
    rw [show 4 * k * K / (π * √(pairDetK u)) = 4 * (k * K) / π * (1 / √(pairDetK u)) by ring]
    gcongr
    exact hv_mi1.invSdetK_ge
  have hac_m : MemI (4 * ((pairU1 u * pairU2 u) * (pairRb u * v) *
      (1 + u_s ^ 2 * pairD u)) / qpQm_lb) acIv :=
    hac_iv ▸ by memI_auto [hv2.hu1_m, hv2.hu2_m, hv1.hd_m, hv_mi1.qpQm_lo_pos]
  have hk_m : MemI k kIv' := hk_iv ▸ by memI_auto [hv_mi1.detM2_mem, hv_mi1.detM2_lo_pos]
  have hbound : _ ≤ valI (Cert.ivAdd acIv (Cert.ivMul tcIv facIv)).hi :=
    (by gcongr : ac + (cx_a + max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) -
          pairCxe (pairU1 u) (pairU2 u) (pairRb u) (pairD u)) * k + cx_b * k ^ 2) *
        (4 * k * K / (π * √(pairDetK u))) ≤
      4 * ((pairU1 u * pairU2 u) * (pairRb u * v) * (1 + u_s ^ 2 * pairD u)) / qpQm_lb +
        (cx_a + (max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) - 4) * k +
          cx_b * k ^ 2)) * (4 * (k * K) / π * valI invSdetK)).trans
      (by memI_auto : MemI _ (Cert.ivAdd acIv (Cert.ivMul tcIv facIv))).le_hi
  refine ⟨le_trans ?_ hbound, hbound⟩
  positivity

private theorem planarModelIn_sound {b : Cert.BoxI} {st : Cert.PlanarStep} {invSdetK : Int}
    {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {md : Cert.PlanarModel}
    (hmd : Cert.planarModelIn b invSdetK s1 s2 = some md)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2) :
    PlanarModelValid u b st md := by
  unfold Cert.planarModelIn at hmd
  split at hmd
  · cases hmd
  rename_i mi1 hmi1
  split at hmd
  · cases hmd
  rename_i mi2 hmi2
  have hv_mi1 := planarModelIn1_sound hmi1 ho1 hm hv1 hv2
  simp only [bindIval_eq, bindInt_eq, Option.some.injEq] at hmd
  subst hmd
  rcases mi2 with ⟨acx, ace, k2, k1, cxmB, cemB, cabM4⟩
  unfold Cert.planarModelIn2 at hmi2
  simp only [bindIval_eq, Option.some.injEq, Cert.ModelIn2.mk.injEq] at hmi2
  obtain ⟨hacx, hace, hk2, hk1, hcxmB, hcemB, hcabM4⟩ := hmi2
  obtain ⟨hK00_nn, hK11_nn, _⟩ := pair_k00_k11_k01_psd hadm hv1.hD_pos
  have ho2_nn : 0 ≤ pairO2 u := ho1.trans ho12
  have hvx_nn : 0 ≤ pairVx u := pairVx_nonneg hadm
  have hvy_nn : 0 ≤ pairVy u := pairVy_nonneg hadm
  have hD_pos := hv1.hD_pos
  have hcex := hv1.hcex
  have hu1_nn : 0 ≤ pairU1 u := div_nonneg ho1 hv1.hD_pos.le
  have hu2_nn : 0 ≤ pairU2 u := div_nonneg ho2_nn hv1.hD_pos.le
  have hx1_abs : |pairX1 u| < 1 := abs_of_nonneg (mul_nonneg hu1_nn hv1.hrb_pos.le) ▸ hv2.hx1_lt
  have hx2_abs : |pairX2 u| < 1 := abs_of_nonneg (mul_nonneg hu2_nn hv1.hrb_pos.le) ▸ hv2.hx2_lt
  have h1mx1 : 0 < 1 - pairX1 u := by linarith only [hv2.hx1_lt]
  have h1mx2 : 0 < 1 - pairX2 u := by linarith only [hv2.hx2_lt]
  have hcxm_nn :=
    pairCxMax_nonneg (x := pairX1 u) (d := pairDetM u) hu2_nn hvy_nn hx2_abs hx1_abs.ne
      hv2.hdetM_pos.ne'
  have hcem_nn :=
    pairCxMax_nonneg (x := pairX2 u) (d := pairDetM u) hu1_nn hvx_nn hx1_abs hx2_abs.ne
      hv2.hdetM_pos.ne'
  have hcxm_m : MemI (pairCxMax (pairU2 u) (pairVy u) (pairX1 u) (pairX2 u) (pairDetM u)) cxmB :=
    hcxmB ▸ (cuReal_mul_eq_pairCxMax ho2_nn hvy_nn hv1.hD_pos).symm ▸ memI_mul hv2.hcxU_m hm.o2
  have hcem_m : MemI (pairCxMax (pairU1 u) (pairVx u) (pairX2 u) (pairX1 u) (pairDetM u)) cemB :=
    hcemB ▸ (cuReal_mul_eq_pairCxMax ho1 hvx_nn hv1.hD_pos).symm ▸ memI_mul hv2.hceU_m hm.o1
  have hcabM4_m : MemI (max 0 (pairCAB (pairX1 u) (pairX2 u) (pairP u) (pairDetM u) - 4)) cabM4 :=
    hcabM4 ▸ by memI_auto [hv2.hcAB_m]
  obtain ⟨hbK0_nn, hbK0_bound⟩ := planarModelIn_marginal_bound hv1 hv2 hv_mi1 hm.rb hu1_nn hu2_nn
    hcabM4_m hv1.hvy_m hv2.hu2_m hv2.homx2_m hv1.hk00_m hcxm_m hcem_m
    hvy_nn hu2_nn h1mx2.le hK00_nn hcxm_nn hcem_nn hacx hk2 rfl
  obtain ⟨hbK1_nn, hbK1_bound⟩ := planarModelIn_marginal_bound hv1 hv2 hv_mi1 hm.rb hu1_nn hu2_nn
    hcabM4_m hv1.hvx_m hv2.hu1_m hv2.homx1_m hv1.hk11_m hcem_m hcxm_m
    hvx_nn hu1_nn h1mx1.le hK11_nn hcem_nn hcxm_nn hace hk1 rfl
  have hin := pairCost_zero_le_planar_in hadm.1 ho1 ho2_nn hv1.hrb_pos hv1.hcex
    hv1.hD_pos hv2.hx1_lt hv2.hx2_lt hv1.hvxy hv_mi1.detM2_pos hv_mi1.detK_pos hv1.hcorr
  dsimp only at hin
  refine ⟨⟨_, _, 0, 0, 0, 0, 0,
    hbK0_nn, memI_const _, hbK1_nn, memI_const _,
    (by linarith only [hv_mi1.cxe_ge_four] : (0 : ℝ) ≤ _).trans hv_mi1.cxe_le,
    memI_zero, memI_zero, memI_zero, memI_zero, le_rfl, memI_zero, ?_⟩⟩
  refine hin.trans ?_
  simp only [Cert.ivConst, valI_zero, zero_mul, add_zero]
  have := hv1.hcex
  gcongr
  · exact hbK0_bound
  · exact hbK1_bound
  · exact hv_mi1.cxe_le

theorem planarStageModel_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s2 : Cert.PlanarS2} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel}
    (hmd : Cert.planarStageModel b st s1 s2 s3 = some md)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv2 : PlanarS2Valid u s2) (hv3 : PlanarS3Valid u b s3) :
    PlanarModelValid u b st md := by
  cases hregion : st.region with
  | exterior =>
    exact planarModelOut_sound (by simpa only [Cert.planarStageModel, hregion] using hmd)
      hadm ho1 ho12 hm hv1 hv2 hv3
  | interior invSdetK =>
    exact planarModelIn_sound (by simpa only [Cert.planarStageModel, hregion] using hmd)
      hadm ho1 ho12 hm hv1 hv2

end Space

end Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant
