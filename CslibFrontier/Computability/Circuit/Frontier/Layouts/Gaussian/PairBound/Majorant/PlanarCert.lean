/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Majorant.Box
import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Majorant.PlanarModels

/-!
# Soundness of planar certificate stages 4–5 and `chkPlanar_sound`

This module completes the planar leaf verifier soundness proof by combining the stage 1–3 and
exterior/interior model bounds from `PlanarModels.lean` with:

* Stage 4 (`planarStage4_sound`): weighted AM-GM elimination of `√(K00 * K11)` and bilinear
  midpoint expansion of the rational residual contribution `(ck0 * K00 + ck1 * K11) / (4 * π * √D)`.
* Stage 5 (`planarStage5_sound`): Schur Lagrange penalties, quadratic Taylor expansions of the six
  `arccos` majorants around box midpoints, and six independent one-dimensional quadratic maxima via
  `bound1dIv_sound`.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.chkPlanar_sound`: any box accepted by
  `Cert.chkPlanar` satisfies `BoxValid`.

## Implementation notes

The scalar inputs to the bilinear midpoint expansion are bundled in `RectExpandCtx`, avoiding
`let`-bindings in the statement of `planarStage4_rect_expand`. The two symmetric per-endpoint
remainder bounds (`stage4_endpoint_rem`) and the six quadratic `arccos` Taylor bounds
(`quad_taylor_le`) are factored as private lemmas shared across their call sites.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant

section Space

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Stage 4: weighted AM-GM and bilinear midpoint expansion -/

private structure PlanarS4Valid (u : Fin 4 → E) (b : Cert.BoxI)
    (s3 : Cert.PlanarS3) (md : Cert.PlanarModel) (s4 : Cert.PlanarS4) : Prop where
  hm : ∃ ck0 ck1 rectM_r cD_r cSKK_r invM_r gM_r cEx_sl1 cEx_sl2 cEx_curv bK0_sl bK1_sl W : ℝ,
    MemI ck0 s4.ck0 ∧ MemI ck1 s4.ck1 ∧
    MemI rectM_r s4.rectM ∧ MemI cD_r s4.cD ∧
    MemI invM_r s3.invM ∧ MemI gM_r s3.gM ∧
    MemI bK0_sl md.bK0Sl ∧ MemI bK1_sl md.bK1Sl ∧
    MemI cEx_sl1 md.cExSl1 ∧ MemI cEx_sl2 md.cExSl2 ∧
    MemI cEx_curv md.cExCurv ∧
    MemI cSKK_r s4.cSKKHi ∧ MemI W s4.cSKKIv ∧
    pairCost u 0 ≤
      planarAngleSum u +
      rectM_r + valI s4.remBilin +
      (-((ck0 * invM_r + (ck0 * (boxMid b.o10 b.o11) ^ 2) * gM_r) / 2) / (4 * π) +
          cD_r * (((1 + boxMid b.b0 b.b1) / 2) / 2)) * (pairSab u - boxMid b.a0 b.a1) +
      (-((ck1 * invM_r + (ck1 * (boxMid b.o20 b.o21) ^ 2) * gM_r) / 2) / (4 * π) +
          cD_r * (((1 + boxMid b.a0 b.a1) / 2) / 2)) * (pairScd u - boxMid b.b0 b.b1) +
      (-(2 * (cD_r * boxMid b.r0 b.r1))) * (pairRb u - boxMid b.r0 b.r1) -
      cD_r * (pairRb u - boxMid b.r0 b.r1) ^ 2 +
      (-(2 * (ck0 * (boxMid b.o10 b.o11 * (((1 + boxMid b.a0 b.a1) / 2) * gM_r)))) /
          (4 * π) + (bK1_sl + cEx_sl1 * W)) * (pairO1 u - boxMid b.o10 b.o11) +
      (-(2 * (ck1 * (boxMid b.o20 b.o21 * (((1 + boxMid b.b0 b.b1) / 2) * gM_r)))) /
          (4 * π) + (bK0_sl + cEx_sl2 * W)) * (pairO2 u - boxMid b.o20 b.o21) +
      cEx_curv * cSKK_r *
        ((pairO1 u - boxMid b.o10 b.o11) ^ 2 + (pairO2 u - boxMid b.o20 b.o21) ^ 2)

private noncomputable abbrev stage4Rem (δ cInv dD P f g gM Q q : ℝ) : ℝ :=
  (-δ / 2) * (-cInv * dD) + -(P - f) * (g - gM) + -(Q - q) * (δ / 2) * gM

private theorem mul_le_of_abs_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    x * y ≤ a * b :=
  (le_abs_self _).trans ((abs_mul x y).trans_le
    (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)))

/-- One endpoint's second-order remainder in `planarStage4_sound`, bounded term by term. -/
private theorem remainder_le {δ c e P f g gM Q q dHi dL fVar gVar qVar : ℝ}
    (hδ : |δ| ≤ dHi) (he : |c * e| ≤ dL) (hP : |P - f| ≤ fVar) (hg : |g - gM| ≤ gVar)
    (hQ : |Q - q| ≤ qVar) (hgM : 0 ≤ gM) :
    stage4Rem δ c e P f g gM Q q ≤
      dHi / 2 * dL + (fVar * gVar + (dHi / 2 * qVar) * gM) := by
  have hδ2 : |-(δ / 2)| ≤ dHi / 2 := by
    rw [abs_neg, abs_div, abs_two]
    gcongr
  dsimp only [stage4Rem]
  linarith only [
    (show -(δ / 2) * -(c * e) = -δ / 2 * (-c * e) by ring) ▸
      mul_le_of_abs_le hδ2 (abs_neg (c * e) ▸ he),
    mul_le_of_abs_le (abs_neg (P - f) ▸ hP) hg,
    mul_le_mul_of_nonneg_right
      ((show -(δ / 2) * (Q - q) = -(Q - q) * (δ / 2) by ring) ▸ mul_le_of_abs_le hδ2 hQ) hgM]

/-- Scalar context for the bilinear midpoint expansion in `planarStage4_rect_expand`. -/
private structure RectExpandCtx where
  ck0 : ℝ
  ck1 : ℝ
  a_m : ℝ
  b_m : ℝ
  r_m : ℝ
  o1_m : ℝ
  o2_m : ℝ
  sab : ℝ
  scd : ℝ
  rb : ℝ
  o1 : ℝ
  o2 : ℝ
  invM_r : ℝ
  cInv_r : ℝ
  gM_r : ℝ
  gSl_r : ℝ

private noncomputable abbrev RectExpandCtx.vx_m (c : RectExpandCtx) : ℝ := (1 + c.a_m) / 2
private noncomputable abbrev RectExpandCtx.vy_m (c : RectExpandCtx) : ℝ := (1 + c.b_m) / 2
private noncomputable abbrev RectExpandCtx.D (c : RectExpandCtx) : ℝ :=
  (1 + c.sab) / 2 * ((1 + c.scd) / 2) - c.rb ^ 2
private noncomputable abbrev RectExpandCtx.D_m (c : RectExpandCtx) : ℝ :=
  c.vx_m * c.vy_m - c.r_m ^ 2
private noncomputable abbrev RectExpandCtx.N (c : RectExpandCtx) : ℝ :=
  c.ck0 * ((1 - c.sab) / 2) + c.ck1 * ((1 - c.scd) / 2)
private noncomputable abbrev RectExpandCtx.F (c : RectExpandCtx) : ℝ :=
  c.ck0 * (c.o1 ^ 2 * ((1 + c.sab) / 2)) + c.ck1 * (c.o2 ^ 2 * ((1 + c.scd) / 2))
private noncomputable abbrev RectExpandCtx.N_m (c : RectExpandCtx) : ℝ :=
  c.ck0 * ((1 - c.a_m) / 2) + c.ck1 * ((1 - c.b_m) / 2)
private noncomputable abbrev RectExpandCtx.F_m (c : RectExpandCtx) : ℝ :=
  c.ck0 * (c.o1_m ^ 2 * c.vx_m) + c.ck1 * (c.o2_m ^ 2 * c.vy_m)
private noncomputable abbrev RectExpandCtx.rectM (c : RectExpandCtx) : ℝ :=
  (c.N_m * c.invM_r - c.F_m * c.gM_r) / (4 * π)
private noncomputable abbrev RectExpandCtx.cD (c : RectExpandCtx) : ℝ :=
  (c.F_m * c.gSl_r - c.N_m * c.cInv_r) / (4 * π)

private theorem planarStage4_rect_expand (c : RectExpandCtx) {rem0 rem1 dA dB vRemD vRemB : ℝ}
    (hck0_nn : 0 ≤ c.ck0) (hck1_nn : 0 ≤ c.ck1)
    (hsab : c.sab ≤ 1) (hscd : c.scd ≤ 1) (hgM_nn : 0 ≤ c.gM_r)
    (hvxM_nn : 0 ≤ c.vx_m) (hvyM_nn : 0 ≤ c.vy_m)
    (hsec_ineq : 1 / √c.D ≤ c.invM_r - c.cInv_r * (c.D - c.D_m))
    (htan_ineq : c.gM_r - c.gSl_r * (c.D - c.D_m) ≤ 1 / (c.D * √c.D))
    (hrem0 : stage4Rem (c.sab - c.a_m) c.cInv_r (c.D - c.D_m)
      (c.o1 ^ 2 * ((1 + c.sab) / 2)) (c.o1_m ^ 2 * c.vx_m)
      (1 / (c.D * √c.D)) c.gM_r (c.o1 ^ 2) (c.o1_m ^ 2) ≤ rem0)
    (hrem1 : stage4Rem (c.scd - c.b_m) c.cInv_r (c.D - c.D_m)
      (c.o2 ^ 2 * ((1 + c.scd) / 2)) (c.o2_m ^ 2 * c.vy_m)
      (1 / (c.D * √c.D)) c.gM_r (c.o2 ^ 2) (c.o2_m ^ 2) ≤ rem1)
    (hremDiv : (c.ck0 * rem0 + c.ck1 * rem1) / (4 * π) ≤ vRemD)
    (hda : |c.sab - c.a_m| ≤ dA) (hdb : |c.scd - c.b_m| ≤ dB)
    (hcD_bilin : |c.cD| * (dA * dB / 4) ≤ vRemB) :
    (c.ck0 * ((1 - c.sab) / 2 - c.o1 ^ 2 * ((1 + c.sab) / 2) / c.D) +
        c.ck1 * ((1 - c.scd) / 2 - c.o2 ^ 2 * ((1 + c.scd) / 2) / c.D)) / (4 * π * √c.D) ≤
      c.rectM +
      (-((c.ck0 * c.invM_r + (c.ck0 * c.o1_m ^ 2) * c.gM_r) / 2) / (4 * π) +
        c.cD * (c.vy_m / 2)) * (c.sab - c.a_m) +
      (-((c.ck1 * c.invM_r + (c.ck1 * c.o2_m ^ 2) * c.gM_r) / 2) / (4 * π) +
        c.cD * (c.vx_m / 2)) * (c.scd - c.b_m) +
      (-(2 * (c.cD * c.r_m))) * (c.rb - c.r_m) - c.cD * (c.rb - c.r_m) ^ 2 +
      (-(2 * (c.ck0 * (c.o1_m * (c.vx_m * c.gM_r)))) / (4 * π)) * (c.o1 - c.o1_m) +
      (-(2 * (c.ck1 * (c.o2_m * (c.vy_m * c.gM_r)))) / (4 * π)) * (c.o2 - c.o2_m) +
      vRemD + vRemB := by
  set δ_a := c.sab - c.a_m
  set δ_b := c.scd - c.b_m
  set R0 := stage4Rem δ_a c.cInv_r (c.D - c.D_m) (c.o1 ^ 2 * ((1 + c.sab) / 2))
    (c.o1_m ^ 2 * c.vx_m) (1 / (c.D * √c.D)) c.gM_r (c.o1 ^ 2) (c.o1_m ^ 2)
  set R1 := stage4Rem δ_b c.cInv_r (c.D - c.D_m) (c.o2 ^ 2 * ((1 + c.scd) / 2))
    (c.o2_m ^ 2 * c.vy_m) (1 / (c.D * √c.D)) c.gM_r (c.o2 ^ 2) (c.o2_m ^ 2)
  set L := c.N * (c.invM_r - c.cInv_r * (c.D - c.D_m)) +
    (-c.F_m * (c.gM_r - c.gSl_r * (c.D - c.D_m)) - (c.F - c.F_m) * c.gM_r -
      (c.F - c.F_m) * (1 / (c.D * √c.D) - c.gM_r))
  have hKK_eq : (c.ck0 * ((1 - c.sab) / 2 - c.o1 ^ 2 * ((1 + c.sab) / 2) / c.D) +
        c.ck1 * ((1 - c.scd) / 2 - c.o2 ^ 2 * ((1 + c.scd) / 2) / c.D)) / (4 * π * √c.D) =
      (c.N * (1 / √c.D) - c.F * (1 / (c.D * √c.D))) / (4 * π) := by
    simp only [RectExpandCtx.N, RectExpandCtx.F, div_eq_mul_inv, mul_inv]
    ring
  have hdiv_step : (c.N * (1 / √c.D) - c.F * (1 / (c.D * √c.D))) / (4 * π) ≤ L / (4 * π) := by
    have hN_nn : 0 ≤ c.N := add_nonneg
      (mul_nonneg hck0_nn (div_nonneg (sub_nonneg.mpr hsab) two_pos.le))
      (mul_nonneg hck1_nn (div_nonneg (sub_nonneg.mpr hscd) two_pos.le))
    have hFm_nn : 0 ≤ c.F_m := by
      dsimp only [RectExpandCtx.F_m]
      positivity
    gcongr
    dsimp only [L]
    linarith only [mul_le_mul_of_nonneg_left hsec_ineq hN_nn,
      mul_le_mul_of_nonneg_left htan_ineq hFm_nn, show -c.F * (1 / (c.D * √c.D)) =
        -c.F_m * (1 / (c.D * √c.D)) - (c.F - c.F_m) * c.gM_r -
        (c.F - c.F_m) * (1 / (c.D * √c.D) - c.gM_r) by ring]
  have hid : L / (4 * π) = c.rectM + (-((c.ck0 * c.invM_r + (c.ck0 * c.o1_m ^ 2) * c.gM_r) / 2) /
      (4 * π) + c.cD * (c.vy_m / 2)) * δ_a + (-((c.ck1 * c.invM_r + (c.ck1 * c.o2_m ^ 2) *
      c.gM_r) / 2) / (4 * π) + c.cD * (c.vx_m / 2)) * δ_b + (-(2 * (c.cD * c.r_m))) *
      (c.rb - c.r_m) - c.cD * (c.rb - c.r_m) ^ 2 + (-(2 * (c.ck0 * (c.o1_m * (c.vx_m * c.gM_r)))) /
      (4 * π)) * (c.o1 - c.o1_m) + (-(2 * (c.ck1 * (c.o2_m * (c.vy_m * c.gM_r)))) / (4 * π)) *
      (c.o2 - c.o2_m) - (c.ck0 * c.vx_m * c.gM_r * (c.o1 - c.o1_m) ^ 2 + c.ck1 * c.vy_m * c.gM_r *
      (c.o2 - c.o2_m) ^ 2) / (4 * π) + c.cD * (δ_a * δ_b / 4) + (c.ck0 * R0 + c.ck1 * R1) /
      (4 * π) := by
    dsimp only [L, R0, R1, stage4Rem, RectExpandCtx.rectM, RectExpandCtx.cD, RectExpandCtx.D,
      RectExpandCtx.D_m, RectExpandCtx.N, RectExpandCtx.N_m, RectExpandCtx.F, RectExpandCtx.F_m,
      RectExpandCtx.vx_m, RectExpandCtx.vy_m, δ_a, δ_b]
    ring
  have hbilin : c.cD * (δ_a * δ_b / 4) ≤ vRemB := (mul_le_of_abs_le le_rfl
    (((abs_div (δ_a * δ_b) 4).trans (congrArg (_ / ·) (abs_of_pos four_pos))).trans_le
      (div_le_div_of_nonneg_right ((abs_mul _ _).trans_le
        (mul_le_mul hda hdb (abs_nonneg _) ((abs_nonneg _).trans hda))) four_pos.le))).trans
    hcD_bilin
  linarith only [hKK_eq, hdiv_step, hid, hbilin, show 0 ≤ (c.ck0 * c.vx_m * c.gM_r *
      (c.o1 - c.o1_m) ^ 2 + c.ck1 * c.vy_m * c.gM_r * (c.o2 - c.o2_m) ^ 2) / (4 * π) by positivity,
    (by gcongr : (c.ck0 * R0 + c.ck1 * R1) / (4 * π) ≤
      (c.ck0 * rem0 + c.ck1 * rem1) / (4 * π)).trans hremDiv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Interval enclosure of one endpoint's second-order remainder `stage4Rem` (reused for both
endpoints `0` and `1` in `planarStage4_sound`). -/
private theorem stage4_endpoint_rem {u : Fin 4 → E} {b : Cert.BoxI} {s3 : Cert.PlanarS3}
    {cInv_r gM_r : ℝ}
    (hdLMax_le : |cInv_r * (pairD u - boxMidD b)| ≤ valI s3.dLMax)
    (hgVar_le : |1 / (pairD u * √(pairD u)) - gM_r| ≤ valI s3.gVarMax)
    (hgM_nn : 0 ≤ gM_r) (hgM_m : MemI gM_r s3.gM)
    {{s s_m o o_m v v_m : ℝ}} {{dHi : Int}} {{oIv oMIv vIv vMIv : Cert.Ival}}
    (hδ : |s - s_m| ≤ valI dHi) (ho : MemI o oIv) (hoM : MemI o_m oMIv)
    (hv : MemI v vIv) (hvM : MemI v_m vMIv) :
    ∃ r : ℝ,
      MemI r (Cert.ivAdd
        (Cert.ivMul (Cert.ivDivInt (Cert.ivConst dHi) 2) (Cert.ivConst s3.dLMax))
        (Cert.ivAdd
          (Cert.ivMul (Cert.ivConst (Cert.ivAbs (Cert.ivSub (Cert.ivMul (Cert.ivSq oIv) vIv)
            (Cert.ivMul (Cert.ivSq oMIv) vMIv))).hi) (Cert.ivConst s3.gVarMax))
          (Cert.ivMul (Cert.ivMul (Cert.ivDivInt (Cert.ivConst dHi) 2)
            (Cert.ivConst (Cert.ivAbs (Cert.ivSub (Cert.ivSq oIv) (Cert.ivSq oMIv))).hi))
            s3.gM))) ∧
      stage4Rem (s - s_m) cInv_r (pairD u - boxMidD b)
        (o ^ 2 * v) (o_m ^ 2 * v_m) (1 / (pairD u * √(pairD u))) gM_r (o ^ 2) (o_m ^ 2) ≤ r := by
  have hfVar : |o ^ 2 * v - o_m ^ 2 * v_m| ≤
      valI (Cert.ivAbs (Cert.ivSub (Cert.ivMul (Cert.ivSq oIv) vIv)
        (Cert.ivMul (Cert.ivSq oMIv) vMIv))).hi := (by memI_auto : MemI _ _).le_hi
  have hoSqVar : |o ^ 2 - o_m ^ 2| ≤
      valI (Cert.ivAbs (Cert.ivSub (Cert.ivSq oIv) (Cert.ivSq oMIv))).hi :=
    (by memI_auto : MemI _ _).le_hi
  exact ⟨_, by memI_auto, remainder_le hδ hdLMax_le hfVar hgVar_le hoSqVar hgM_nn⟩

private theorem memI_div4pi {x : ℝ} {iv : Cert.Ival} (h : MemI x iv) :
    MemI (x / (4 * π)) (Cert.ivDivPos iv Cert.ivFourPi) :=
  memI_divPos h memI_fourPi four_pi_lo_pos

private theorem memI_half {x : ℝ} {iv : Cert.Ival} (h : MemI x iv) :
    MemI (x / 2) (Cert.ivDivInt iv 2) :=
  memI_div_ofNat 2 h

private theorem memI_linComb {c0 c1 : Int} {x0 x1 : ℝ} {i0 i1 : Cert.Ival}
    (h0 : MemI x0 i0) (h1 : MemI x1 i1) :
    MemI (valI c0 * x0 + valI c1 * x1)
      (Cert.ivAdd (Cert.ivMul (Cert.ivConst c0) i0) (Cert.ivMul (Cert.ivConst c1) i1)) :=
  memI_add (memI_mul (memI_const c0) h0) (memI_mul (memI_const c1) h1)

private def stage4Ck (cExM cEx : Int) (bIv : Cert.Ival) (rI : Int) : Int :=
  (Cert.ivAdd bIv (Cert.ivDivInt (Cert.ivMul
    (Cert.ivConst (Cert.ivMul (Cert.ivConst cExM) (Cert.ivConst cEx)).hi) (Cert.ivConst rI)) 2)).hi

private theorem stage4_ck_bound {cExM_i cEx_i rI : Int} {bK K : ℝ} {bIv : Cert.Ival}
    (hcM : 0 ≤ valI cExM_i) (hcE : 0 ≤ valI cEx_i) (hb : 0 ≤ bK) (hr : 0 ≤ valI rI)
    (hbm : MemI bK bIv) (hK : 0 ≤ K) :
    0 ≤ valI (stage4Ck cExM_i cEx_i bIv rI) ∧
      (bK + valI cExM_i * valI cEx_i * valI rI / 2) * K ≤
        valI (stage4Ck cExM_i cEx_i bIv rI) * K := by
  have hmul := (memI_mul (memI_const cExM_i) (memI_const cEx_i)).le_hi
  have hge : bK + valI (Cert.ivMul (Cert.ivConst cExM_i) (Cert.ivConst cEx_i)).hi * valI rI / 2 ≤
      valI (stage4Ck cExM_i cEx_i bIv rI) := (by memI_auto : MemI _ _).le_hi
  have hle : bK + valI cExM_i * valI cEx_i * valI rI / 2 ≤ valI (stage4Ck cExM_i cEx_i bIv rI) := by
    nlinarith only [hmul, hge, hr]
  exact ⟨le_trans (by positivity) hle, mul_le_mul_of_nonneg_right hle hK⟩

omit [BorelSpace E] in
private theorem planarStage4_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel} {s4 : Cert.PlanarS4}
    (hs4 : Cert.planarStage4 b st s1 s3 md = some s4)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv3 : PlanarS3Valid u b s3)
    (hvmd : PlanarModelValid u b st md) :
    PlanarS4Valid u b s3 md s4 := by
  simp only [Cert.planarStage4, Cert.planarStage4a, bindIval_eq, bindInt_eq] at hs4
  cases hs4
  obtain ⟨cInv_r, invM_r, gM_r, gSl_r, _, hcInv_m, hinvM_m, hgM_nn, hgM_m, hgSl_m, hsec_ineq,
    hdLMax_le, htan_ineq, hgVar_le⟩ := hv3.hsec
  obtain ⟨bK0_m, bK1_m, bK0_sl, bK1_sl, cEx_sl1, cEx_sl2, cEx_curv, hbK0_nn, hbK0_m, hbK1_nn,
    hbK1_m, hcM, hb0s, hb1s, hsl1, hsl2, hcn, hcm, hpc_md⟩ := hvmd.hm
  obtain ⟨hK0, hK1, _⟩ := pair_k00_k11_k01_psd hadm hv1.hD_pos
  have hiD : 0 ≤ (4 * π * √(pairD u))⁻¹ := by positivity
  let mc := memI_const
  set invRxy := (Cert.ivDivPos (Cert.ivConst Cert.certScale) (Cert.ivConst st.rxy)).hi
  have hinvRxy_ge := (memI_divPos memI_one (mc st.rxy) hv1.hrxy_i).le_hi
  have hiR_nn := (div_nonneg zero_le_one hv1.hrxy.le).trans hinvRxy_ge
  have hamgm : √(pairK00 u * pairK11 u) ≤ (valI st.rxy * pairK00 u + valI invRxy * pairK11 u) / 2 :=
    sqrt_le_iff.mpr ⟨by nlinarith only [hv1.hrxy, hiR_nn, hK0, hK1], by
      nlinarith only [hK0, hK1,
        sq_nonneg (valI st.rxy * pairK00 u - valI invRxy * pairK11 u),
        mul_one_div_cancel hv1.hrxy.ne' ▸ mul_le_mul_of_nonneg_left hinvRxy_ge hv1.hrxy.le]⟩
  obtain ⟨h0, hc0⟩ := stage4_ck_bound hcM hv1.hcex hbK0_nn hv1.hrxy.le hbK0_m (mul_nonneg hK0 hiD)
  obtain ⟨h1, hc1⟩ := stage4_ck_bound hcM hv1.hcex hbK1_nn hiR_nn hbK1_m (mul_nonneg hK1 hiD)
  let ck0 := stage4Ck md.cExM.hi st.expectation.upper md.bK0M st.rxy
  let ck1 := stage4Ck md.cExM.hi st.expectation.upper md.bK1M invRxy
  let sKK := (Cert.ivDivInt (Cert.ivAdd (Cert.ivMul (Cert.ivConst st.rxy) (Cert.ivConst s1.k00.hi))
    (Cert.ivMul (Cert.ivConst invRxy) (Cert.ivConst s1.k11.hi))) 2).hi
  have hsKK_ge : √(pairK00 u * pairK11 u) ≤ valI sKK := hamgm.trans ((by nlinarith only [hv1.hrxy,
    hiR_nn, hv1.hk00_m.le_hi, hv1.hk11_m.le_hi] : _ ≤ _).trans (memI_half (memI_linComb (mc _)
      (mc _))).le_hi)
  have hW_mem : MemI (planarWeight u st) ⟨0, _⟩ := ⟨valI_zero.symm ▸ div_nonneg (mul_nonneg hv1.hcex
    (sqrt_nonneg _)) (by positivity), (div_le_div₀ (mul_nonneg hv1.hcex ((sqrt_nonneg _).trans
    hsKK_ge)) (mul_le_mul_of_nonneg_left hsKK_ge hv1.hcex) (mul_pos (by positivity) hv1.hslo)
    (mul_le_mul_of_nonneg_left hv1.hslo_sD (by positivity))).trans (memI_divPos (memI_mul (mc _)
    (mc sKK)) (memI_mul memI_fourPi (mc st.slo)) (four_pi_mul_const_lo_pos hv1.hslo_i)).le_hi⟩
  let ctx : RectExpandCtx := ⟨valI ck0, valI ck1, boxMid b.a0 b.a1, boxMid b.b0 b.b1, boxMid b.r0
    b.r1, boxMid b.o10 b.o11, boxMid b.o20 b.o21, pairSab u, pairScd u, pairRb u, pairO1 u,
    pairO2 u, invM_r, cInv_r, gM_r, gSl_r⟩
  have hNm_m := memI_linComb (c0 := ck0) (c1 := ck1) (memI_half (memI_sub memI_one hv3.haM))
    (memI_half (memI_sub memI_one hv3.hbM))
  have hFm_m := memI_linComb (c0 := ck0) (c1 := ck1) (memI_mul (memI_sq hv3.ho1M) hv3.hvxM)
    (memI_mul (memI_sq hv3.ho2M) hv3.hvyM)
  have hcD_m := memI_div4pi (memI_sub (memI_mul hFm_m hgSl_m) (memI_mul hNm_m hcInv_m))
  obtain ⟨_, hrem0_m, hrem0_real⟩ := stage4_endpoint_rem hdLMax_le hgVar_le hgM_nn hgM_m
    hv3.hda.1 hm.o1 hv3.ho1M hv1.hvx_m hv3.hvxM
  obtain ⟨_, hrem1_m, hrem1_real⟩ := stage4_endpoint_rem hdLMax_le hgVar_le hgM_nn hgM_m
    hv3.hdb.1 hm.o2 hv3.ho2M hv1.hvy_m hv3.hvyM
  have hrect_le := planarStage4_rect_expand ctx h0 h1 (pairSab_le_one hadm)
    (pairScd_le_one hadm) hgM_nn (half_one_add_boxMid_nonneg hv1.ha0 hm.sab.lo_le_hi)
    (half_one_add_boxMid_nonneg hv1.hb0 hm.scd.lo_le_hi) hsec_ineq htan_ineq hrem0_real hrem1_real
    (memI_div4pi (memI_linComb hrem0_m hrem1_m)).le_hi hv3.hda.1 hv3.hdb.1 (memI_mul (memI_abs
    hcD_m) (show MemI (_ / 4) (Cert.ivDivInt _ 4) from memI_div_ofNat 4 (memI_mul (mc _)
      (mc _)))).le_hi
  refine ⟨⟨ctx.ck0, ctx.ck1, ctx.rectM, ctx.cD, _, invM_r, gM_r, cEx_sl1, cEx_sl2, cEx_curv, bK0_sl,
    bK1_sl, planarWeight u st, mc _, mc _, memI_div4pi (memI_sub (memI_mul hNm_m hinvM_m) (memI_mul
    hFm_m hgM_m)), hcD_m, hinvM_m, hgM_m, hb0s, hb1s, hsl1, hsl2, hcm, mc _, hW_mem, ?_⟩⟩
  have hW_curv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW_mem.le_hi hcn)
    (add_nonneg (sq_nonneg (pairO1 u - ctx.o1_m)) (sq_nonneg (pairO2 u - ctx.o2_m)))
  have hcmg := mul_le_mul_of_nonneg_right hamgm (mul_nonneg (mul_nonneg hcM hv1.hcex) hiD)
  simp only [valI_add, ctx, ck0, ck1, stage4Ck, RectExpandCtx.D, RectExpandCtx.vx_m,
    RectExpandCtx.vy_m, pairD, pairVx, pairVy, pairK00, pairK11, div_eq_mul_inv, add_mul,
    mul_add, mul_assoc] at hpc_md hrect_le hc0 hc1 hcmg hW_curv ⊢
  linarith only [hpc_md, hrect_le, hc0, hc1, hcmg, hW_curv]

/-! ### Stage 5: Schur penalties, `arccos` Taylor expansions, and 6-coordinate maximization -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem schurPenalty_nonneg {u : Fin 4 → E} {b : Cert.BoxI} {s3 : Cert.PlanarS3}
    (hadm : IsAdmissiblePair u) (hm : MemBox u b) (hv3 : PlanarS3Valid u b s3)
    {sig : Int} (hsig : sig = 1 ∨ sig = -1) {lam : Int} (hlam_nn : 0 ≤ valI lam)
    (hsr_of_pos : 0 < lam → 0 ≤ Cert.calcSchurRhsHi b sig) :
    0 ≤ (if Cert.iblt 0 lam then
        valI (Cert.ivMul (Cert.ivConst lam)
          (Cert.ivAdd (Cert.ivSub (Cert.ivAdd (Cert.ivDivInt (Cert.ivAdd s3.aM s3.bM) 2)
            (Cert.ivAdd (Cert.ivDivInt (Cert.ivScaleInt 3 s3.rM) 7)
              (Cert.ivDivInt (Cert.ivScaleInt (sig * 16) s3.tM) 35)))
            (Cert.ivConst Cert.c2I))
            (Cert.ivConst (if Cert.iblt 0 lam then Cert.calcSchurRhsHi b sig else 0)))).hi
        else 0) +
      valI lam * ((pairSab u - boxMid b.a0 b.a1) / 2 +
        (pairScd u - boxMid b.b0 b.b1) / 2 +
        3 / 7 * (pairRb u - boxMid b.r0 b.r1) +
        (sig : ℝ) * (16 / 35) * (pairTau u - boxMid b.t0 b.t1)) := by
  by_cases hl : Cert.iblt 0 lam = true
  · rw [ite_eq_left hl, ite_eq_left hl]
    have hmul := mul_nonneg hlam_nn
      (calcSchurRhsHi_sound hadm hm hsig (hsr_of_pos ((iblt_iff 0 lam).mp hl)))
    have hsplit : valI lam * ((pairSab u + pairScd u) / 2 + 3 / 7 * pairRb u +
        (sig : ℝ) * (16 / 35) * pairTau u - 1322905 / 1000000 +
        valI (Cert.calcSchurRhsHi b sig)) =
        valI lam * ((((boxMid b.a0 b.a1 + boxMid b.b0 b.b1) / 2 +
          (3 * boxMid b.r0 b.r1 / 7 + ((sig * 16 : Int) : ℝ) * boxMid b.t0 b.t1 / 35)) -
          valI Cert.c2I) + valI (Cert.calcSchurRhsHi b sig)) +
        valI lam * ((pairSab u - boxMid b.a0 b.a1) / 2 +
          (pairScd u - boxMid b.b0 b.b1) / 2 +
          3 / 7 * (pairRb u - boxMid b.r0 b.r1) +
          (sig : ℝ) * (16 / 35) * (pairTau u - boxMid b.t0 b.t1)) := by
      rw [valI_c2I]
      push_cast
      ring
    refine (hmul.trans_eq hsplit).trans ?_
    gcongr
    exact (by memI_auto [hv3.haM, hv3.hbM, hv3.hrM, hv3.htM] : MemI _ _).le_hi
  · rw [ite_eq_right hl]
    rw [Bool.not_eq_true, iblt_false_iff] at hl
    simp [le_antisymm ((valI_mono hl).trans_eq valI_zero) hlam_nn]

/-- Midpoint quadratic Taylor upper bound for `arccos` from a valid `Cert.QuadI` entry (reused
across the two star edges and four cross edges in `planarStage5_sound`). -/
private theorem quad_taylor_le {q : Cert.QuadI} {c2b : Int} {x m : ℝ} {mIv : Cert.Ival}
    (_ : MemI m mIv) (hq : arccos x ≤ quadEval q x) (hc : c2b ≤ q.c2) :
    arccos x ≤ quadEval q m - quadSlope q m * (x - m) - valI c2b * (x - m) ^ 2 := by
  have ht := hq.trans_eq (quadEval_taylor q x m)
  have hsq := mul_le_mul_of_nonneg_right (valI_mono hc) (sq_nonneg (x - m))
  unfold valI at hsq ⊢
  linarith only [ht, hsq]

private theorem stage5_bound_ab (lam lamM : Int) {invIv gIv cDIv : Cert.Ival} {invM gM cD : ℝ}
    (hinv : MemI invM invIv) (hg : MemI gM gIv) (hcD : MemI cD cDIv) (q : Cert.QuadI)
    {mIv ckIv oIv vIv : Cert.Ival} {m ck o v δ : ℝ} {dHi : Int}
    (hm : MemI m mIv) (hck : MemI ck ckIv) (ho : MemI o oIv) (hv : MemI v vIv)
    (hδ : |δ| ≤ valI dHi ∧ 0 ≤ dHi) :
    (-(quadSlope q m / (2 * π)) +
      (-((ck * invM + ck * o ^ 2 * gM) / 2 / (4 * π)) +
        (cD * (v / 2) + (valI lam + valI lamM) / 2))) * δ -
      valI q.c2 / (2 * π) * δ ^ 2 ≤
    valI (Cert.bound1dIv
      (Cert.ivAdd (Cert.ivNeg (Cert.ivDivPos (Cert.ivQslope q mIv) Cert.ivTwoPi))
        (Cert.ivAdd (Cert.ivNeg (Cert.ivDivPos (Cert.ivDivInt (Cert.ivAdd (Cert.ivMul ckIv invIv)
          (Cert.ivMul (Cert.ivMul ckIv (Cert.ivSq oIv)) gIv)) 2) Cert.ivFourPi))
          (Cert.ivAdd (Cert.ivMul cDIv (Cert.ivDivInt vIv 2))
            (Cert.ivDivInt (Cert.ivConst (lam + lamM)) 2))))
      (Cert.ivDivPos (Cert.ivConst q.c2) Cert.ivTwoPi) dHi) :=
  bound1dIv_sound (by memI_auto [memI_qslope q hm, valI_add lam lamM ▸ memI_const _])
    (by memI_auto) hδ.1 hδ.2

private theorem stage5_bound_o {gIv WIv aOIv : Cert.Ival} {gM W aO : ℝ}
    (hg : MemI gM gIv) (hW : MemI W WIv) (haO : MemI aO aOIv)
    {{slIv ckIv oIv vIv bSlIv cSlIv : Cert.Ival}} {{sl ck o v bSl cSl δ : ℝ}} {{dHi : Int}}
    (hsl : MemI sl slIv) (hck : MemI ck ckIv) (ho : MemI o oIv) (hv : MemI v vIv)
    (hb : MemI bSl bSlIv) (hc : MemI cSl cSlIv) (hδ : |δ| ≤ valI dHi ∧ 0 ≤ dHi) :
    (-(sl / (4 * π)) - 2 * (ck * (o * (v * gM))) / (4 * π) + (bSl + cSl * W)) * δ -
      aO * δ ^ 2 ≤
    valI (Cert.bound1dIv
      (Cert.ivAdd (Cert.ivSub (Cert.ivNeg (Cert.ivDivPos slIv Cert.ivFourPi))
        (Cert.ivDivPos (Cert.ivScaleInt 2 (Cert.ivMul ckIv (Cert.ivMul oIv (Cert.ivMul vIv gIv))))
          Cert.ivFourPi)) (Cert.ivAdd bSlIv (Cert.ivMul cSlIv WIv))) aOIv dHi) :=
  bound1dIv_sound (by memI_auto) haO hδ.1 hδ.2

omit [BorelSpace E] in
private theorem planarStage5_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    {s1 : Cert.PlanarS1} {s3 : Cert.PlanarS3} {md : Cert.PlanarModel} {s4 : Cert.PlanarS4}
    (hs5 : Cert.planarStage5 b st s1 s3 md s4 = true)
    {u : Fin 4 → E} (hadm : IsAdmissiblePair u)
    (ho1 : 0 ≤ pairO1 u) (ho12 : pairO1 u ≤ pairO2 u) (hm : MemBox u b)
    (hv1 : PlanarS1Valid u b st s1) (hv3 : PlanarS3Valid u b s3)
    (hv4 : PlanarS4Valid u b s3 md s4) :
    pairCost u 0 ≤ 27735 / 100000 := by
  rcases h5a : Cert.planarStage5a b st s1 s3 with _ | s5a
  · simp [Cert.planarStage5, h5a] at hs5
  obtain ⟨g_sch, rfl⟩ : _ ∧ _ = s5a := by
    simpa only [Cert.planarStage5a, bindIval_eq, bindInt_eq, Option.ite_none_left_eq_some,
      Option.some.injEq] using h5a
  obtain ⟨ck0, ck1, rectM_r, cD_r, cSKK_r, invM_r, gM_r, cEx_sl1, cEx_sl2, cEx_curv, bK0_sl,
    bK1_sl, W, hck0_m, hck1_m, hrectM_m, hcD_m, hinvM_m, hgM_m, hbK0_sl_m, hbK1_sl_m, hcEx_sl1_m,
    hcEx_sl2_m, hcEx_curv_m, hcSKKHi_m, hW_mem, hpc_s4⟩ := hv4.hm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he02, he13, he03, he12, _⟩ :=
    admissiblePair_root_bounds hadm ho1 ho12
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.and_eq_false_imp, iblt_iff,
    iblt_false_iff] at g_sch
  have hschP := schurPenalty_nonneg hadm hm hv3 (.inl rfl) hv1.hlam fun h => by
    simpa only [h, ↓reduceIte] using g_sch.1 h
  have hschM := schurPenalty_nonneg hadm hm hv3 (.inr rfl) hv1.hlamM fun h => by
    simpa only [h, ↓reduceIte] using g_sch.2 h
  set c2Min := Cert.imin (Cert.imin s1.qc0.c2 s1.qc1.c2) (Cert.imin s1.qc2.c2 s1.qc3.c2)
  obtain ⟨hc2_0, hc2_1, hc2_2, hc2_3⟩ := imin4_le s1.qc0.c2 s1.qc1.c2 s1.qc2.c2 s1.qc3.c2
  have ⟨hsac_m, hsbd_m, hsad_m, hsbc_m⟩ := And.intro (memI_add (memI_add hv3.hrM hv3.ho1M)
    (memI_add hv3.ho2M hv3.htM)) (And.intro (memI_add (memI_sub hv3.hrM hv3.ho1M)
    (memI_sub hv3.htM hv3.ho2M)) (And.intro (memI_sub (memI_add hv3.hrM hv3.ho1M)
    (memI_add hv3.ho2M hv3.htM))
    (memI_sub (memI_sub hv3.hrM hv3.ho1M) (memI_sub hv3.htM hv3.ho2M))))
  have ⟨hsl0, hsl1, hsl2, hsl3⟩ := And.intro (memI_qslope s1.qc0 hsac_m) (And.intro
    (memI_qslope s1.qc1 hsbd_m) (And.intro (memI_qslope s1.qc2 hsad_m) (memI_qslope s1.qc3 hsbc_m)))
  have hc2Pi_m := memI_divPos (memI_const c2Min) memI_pi pi_lo_pos
  simp only [Cert.planarStage5, h5a, Cert.planarStage5b, Cert.planarStage5b1, Cert.planarStage5c,
    bindIval_eq, bindInt_eq, ible_iff] at hs5
  have htot_le := (valI_mono hs5).trans_eq valI_targetI
  simp only [valI_add, valI_ite] at htot_le
  have haO_m := memI_sub hc2Pi_m (memI_mul hcEx_curv_m hcSKKHi_m)
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add hpc_s4 (div_le_div_of_nonneg_right
    (add_le_add (quad_taylor_le hv3.haM hv1.hqa.2 le_rfl) (quad_taylor_le hv3.hbM hv1.hqb.2 le_rfl))
      (by positivity : 0 ≤ 2 * π))) (add_le_add (div_le_div_of_nonneg_right (add_le_add (add_le_add
        (add_le_add (quad_taylor_le hsac_m hv1.hqc0.2 hc2_0) (quad_taylor_le hsbd_m hv1.hqc1.2
        hc2_1)) (quad_taylor_le hsad_m hv1.hqc2.2 hc2_2)) (quad_taylor_le hsbc_m hv1.hqc3.2 hc2_3))
      (by positivity : 0 ≤ 4 * π)) (add_le_add (memI_divPos (memI_add (memI_qeval s1.qa hv3.haM)
        (memI_qeval s1.qb hv3.hbM)) memI_twoPi two_pi_lo_pos).le_hi (memI_div4pi (memI_add
        (memI_add (memI_qeval s1.qc0 hsac_m) (memI_qeval s1.qc1 hsbd_m)) (memI_add
        (memI_qeval s1.qc2 hsad_m) (memI_qeval s1.qc3 hsbc_m)))).le_hi))) (add_le_add
      (add_le_add hschP hschM) (add_le_add hrectM_m.le_hi htot_le))) (add_le_add (add_le_add
      (add_le_add (stage5_bound_ab st.lam st.lamM hinvM_m hgM_m hcD_m s1.qa hv3.haM hck0_m hv3.ho1M
        hv3.hvyM hv3.hda) (stage5_bound_ab st.lam st.lamM hinvM_m hgM_m hcD_m s1.qb hv3.hbM hck1_m
        hv3.ho2M hv3.hvxM hv3.hdb)) (add_le_add (bound1dIv_sound (memI_add (memI_sub (memI_neg
        (memI_div4pi (memI_add (memI_add hsl0 hsl1) (memI_add hsl2 hsl3)))) (memI_ofNat_mul 2
        (memI_mul hcD_m hv3.hrM))) (memI_div_ofNat 7 (memI_ofNat_mul 3 (valI_add st.lam st.lamM ▸
        memI_const _)))) (memI_add hc2Pi_m hcD_m) hv3.hdr.1 hv3.hdr.2) (stage5_bound_o hgM_m hW_mem
        haO_m (memI_add (memI_sub hsl0 hsl1) (memI_sub hsl2 hsl3)) hck0_m hv3.ho1M hv3.hvxM
        hbK1_sl_m hcEx_sl1_m hv3.hdo1))) (add_le_add (stage5_bound_o hgM_m hW_mem haO_m (memI_sub
        (memI_sub hsl0 hsl1) (memI_sub hsl2 hsl3)) hck1_m hv3.ho2M hv3.hvyM hbK0_sl_m hcEx_sl2_m
        hv3.hdo2) (bound1dIv_sound (memI_add (memI_neg (memI_div4pi (memI_sub (memI_add hsl0 hsl1)
        (memI_add hsl2 hsl3)))) (memI_div_ofNat 35 (memI_ofNat_mul 16 (valI_sub st.lam st.lamM ▸
        memI_const _)))) hc2Pi_m hv3.hdt.1 hv3.hdt.2)))
  rw [← sub_nonneg] at hsum ⊢
  convert hsum using 1
  simp only [planarAngleSum, pairSab, pairScd, c2Min, he02, he13, he03, he12, Int.cast_one,
    Int.cast_neg, one_mul, neg_one_mul, div_eq_mul_inv, mul_inv]
  ring

theorem chkPlanar_sound {b : Cert.BoxI} {st : Cert.PlanarStep}
    (hok : Cert.chkPlanar b st = true) : BoxValid (E := E) b := by
  intro u hadm ho1 ho12 hm
  unfold Cert.chkPlanar at hok
  repeat
    split at hok
    · cases hok
  rename_i _ s1 hs1 _ s2 hs2 _ s3 hs3 _ md hmd _ s4 hs4
  have hv1 := planarStage1_sound hs1 hadm ho1 ho12 hm
  have hv2 := planarStage2_sound hs2 hadm ho1 ho12 hm hv1
  have hv3 := planarStage3_sound hs3 hm hv1
  have hvmd := planarStageModel_sound hmd hadm ho1 ho12 hm hv1 hv2 hv3
  exact planarStage5_sound hok hadm ho1 ho12 hm hv1 hv3
    (planarStage4_sound hs4 hadm hm hv1 hv3 hvmd)

end Space

end Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant
