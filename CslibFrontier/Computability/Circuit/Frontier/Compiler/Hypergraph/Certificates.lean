/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Compiler.Hypergraph.Gaussian
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Verified rational dual-LP certificates for bounded-fan-in hypergraphs

This module constructs six explicit `HyperDualCert` witnesses for bounded-fan-in circuits across
`r ∈ {3, 4, 8, 16, 64}`, combining all four straddling-probability regimes of
`CslibFrontier/Computability/Circuit/Frontier/Compiler/Hypergraph/Gaussian.lean`:

1. `cert_r3_sheppard` (`r = 3`, pure Sheppard + star-cone): `hyperCoeff > 44011 / 10000`, with
   `b < 0` (worst-case, average-case, and nondeterministic).
2. `cert_r3_slepian` (`r = 3`, Slepian + star-cone): `hyperCoeff > 44199 / 10000`, with `b < 0`
   (worst-case, average-case, and nondeterministic).
3. `cert_r4_sheppard` (`r = 4`, Sheppard + star-cone): `hyperCoeff > 44792 / 10000`, with `b < 0`
   (worst-case, average-case, and nondeterministic).
4. `cert_r8_slepian` (`r = 8`, Slepian + star-cone): `hyperCoeff > 46666 / 10000`, with `b = 0`
   (worst-case, average-case, and nondeterministic).
5. `cert_r16_slepian` (`r = 16`, Slepian + star-cone): `hyperCoeff > 49798 / 10000`
   (worst-case and average-case).
6. `cert_r64_slepian` (`r = 64`, Slepian): `hyperCoeff > 60012 / 10000`
   (worst-case and average-case).

Every numerical inequality is proved over `ℤ`, `ℚ`, and `ℝ` from `Real.cos_bound_ten`,
`Real.pi_gt_d20`, `Real.pi_lt_d20`, and
`Cslib.ForMathlib.ProbabilityTheory.equicorrStraddle_le_of_poly` without `native_decide`.

## Main results

* `Cslib.Circuits.Frontier.Hypergraph.cert_r3_sheppard`, `cert_r3_slepian`, `cert_r4_sheppard`,
  `cert_r8_slepian`, `cert_r16_slepian`, `cert_r64_slepian`: verified `HyperDualCert` witnesses.
-/

public section

namespace Cslib.Circuits.Frontier.Hypergraph

open ProbabilityTheory Cslib.ForMathlib.ProbabilityTheory Real Set

/-! ### Rational `π`, `cos`, and `arccos / π` upper bounds -/

private abbrev piLo : ℚ := 314159265358979323846 / 10 ^ 20

private abbrev sqrtTwoPiHi : ℚ := 25066282747 / 10 ^ 10

private theorem piLo_lt_pi : (piLo : ℝ) < π := by
  cast_linarith [Real.pi_gt_d20]

private theorem two_mul_pi_le_sq_sqrtTwoPiHi : 2 * π ≤ (sqrtTwoPiHi : ℝ) ^ 2 := by
  cast_linarith [Real.pi_lt_d20]

private def qCosPoly (x : ℚ) : ℚ :=
  1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320

private def qCosErr (x : ℚ) : ℚ :=
  x ^ 10 * (11 / 36288000)

private def qCosUpper (θ : ℚ) : ℚ :=
  if θ ≤ 7 / 10 then qCosPoly θ + qCosErr θ
  else 2 * (qCosPoly (θ / 2) + qCosErr (θ / 2)) ^ 2 - 1

private theorem cos_bounds_of_rat {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((qCosPoly x - qCosErr x : ℚ) : ℝ) ≤ cos (x : ℝ) ∧
      cos (x : ℝ) ≤ ((qCosPoly x + qCosErr x : ℚ) : ℝ) := by
  have hx0R : 0 ≤ (x : ℝ) := Rat.cast_nonneg.mpr hx0
  have hb := Real.cos_bound_ten (x := (x : ℝ)) (by rw [abs_of_nonneg hx0R]; exact_mod_cast hx1)
  rw [abs_of_nonneg hx0R, abs_le] at hb
  push_cast [qCosPoly, qCosErr]
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

private theorem cos_le_qCosUpper {θ : ℚ} (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (hpos : 0 ≤ qCosPoly (θ / 2) - qCosErr (θ / 2)) :
    cos (θ : ℝ) ≤ (qCosUpper θ : ℝ) := by
  unfold qCosUpper
  split_ifs with h7
  · exact (cos_bounds_of_rat hθ0 (h7.trans (by norm_num))).2
  · obtain ⟨hlo, hhi⟩ := cos_bounds_of_rat (x := θ / 2) (by linarith) (by linarith)
    have hcos_nn : 0 ≤ cos ((θ / 2 : ℚ) : ℝ) := (Rat.cast_nonneg.mpr hpos).trans hlo
    rw [show (θ : ℝ) = 2 * ((θ / 2 : ℚ) : ℝ) by push_cast; ring, Real.cos_two_mul]
    rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_pow, Rat.cast_one]
    gcongr

private theorem arccos_div_pi_le_of_qCosUpper {θ ρ_lo : ℚ} {ρ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (hpos : 0 ≤ qCosPoly (θ / 2) - qCosErr (θ / 2))
    (hcu : qCosUpper θ ≤ ρ_lo) (hρ_lo : (ρ_lo : ℝ) ≤ ρ) :
    arccos ρ / π ≤ ((θ / piLo : ℚ) : ℝ) := by
  have hθ0R : 0 ≤ (θ : ℝ) := Rat.cast_nonneg.mpr hθ0
  have harc_le : arccos ρ ≤ (θ : ℝ) :=
    (arccos_le_arccos ((cos_le_qCosUpper hθ0 hθ2 hpos).trans
      ((Rat.cast_le.mpr hcu).trans hρ_lo))).trans_eq
      (arccos_cos hθ0R (((Rat.cast_le.mpr hθ2).trans (by norm_num)).trans Real.two_le_pi))
  rw [Rat.cast_div]
  exact (div_le_div_of_nonneg_right harc_le pi_pos.le).trans
    (div_le_div_of_nonneg_left hθ0R (by norm_num [piLo]) piLo_lt_pi.le)

/-! ### Scaled integer evaluators for `qCosUpper` and `qMomentLower` -/

private def zCosPolyScale (xn : ℤ) (xd : ℕ) : ℤ :=
  let d : ℤ := xd
  36288000 * d ^ 10 - 18144000 * xn ^ 2 * d ^ 8 + 1512000 * xn ^ 4 * d ^ 6 -
    50400 * xn ^ 6 * d ^ 4 + 900 * xn ^ 8 * d ^ 2

private def zCosErrScale (xn : ℤ) : ℤ :=
  11 * xn ^ 10

private theorem zCosPolyScale_div {xn : ℤ} {xd : ℕ} (hxd : xd ≠ 0) :
    (zCosPolyScale xn xd : ℚ) / (36288000 * (xd : ℚ) ^ 10) = qCosPoly ((xn : ℚ) / (xd : ℚ)) := by
  unfold zCosPolyScale qCosPoly
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hxd]
  ring

private theorem zCosErrScale_div {xn : ℤ} {xd : ℕ} (hxd : xd ≠ 0) :
    (zCosErrScale xn : ℚ) / (36288000 * (xd : ℚ) ^ 10) = qCosErr ((xn : ℚ) / (xd : ℚ)) := by
  unfold zCosErrScale qCosErr
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hxd]

private def checkCosBounds (θ ρ_lo : ℚ) : Bool :=
  let θn := θ.num
  let θd := θ.den
  let rn := ρ_lo.num
  let rd := ρ_lo.den
  decide (0 ≤ zCosPolyScale θn (2 * θd) - zCosErrScale θn) &&
    if 10 * θn ≤ 7 * (θd : ℤ) then
      decide ((zCosPolyScale θn θd + zCosErrScale θn) * (rd : ℤ) ≤
        rn * (36288000 * (θd : ℤ) ^ 10))
    else
      let S : ℤ := 36288000 * (2 * (θd : ℤ)) ^ 10
      decide ((2 * (zCosPolyScale θn (2 * θd) + zCosErrScale θn) ^ 2 - S ^ 2) * (rd : ℤ) ≤
        rn * S ^ 2)

private theorem cosBounds_of_check {θ ρ_lo : ℚ} (hc : checkCosBounds θ ρ_lo = true) :
    0 ≤ qCosPoly (θ / 2) - qCosErr (θ / 2) ∧ qCosUpper θ ≤ ρ_lo := by
  rw [← Rat.num_div_den θ, ← Rat.num_div_den ρ_lo]
  have hθd : 0 < θ.den := θ.den_pos
  have hrd : 0 < ρ_lo.den := ρ_lo.den_pos
  rcases Bool.and_eq_true_iff.mp hc with ⟨hc1, hc2⟩
  have hhalf : (((θ.num : ℚ) / θ.den) / 2) = (θ.num : ℚ) / ((2 * θ.den : ℕ) : ℚ) := by
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hhalf, ← zCosPolyScale_div (by omega), ← zCosErrScale_div (by omega), ← sub_div]
    exact div_nonneg (by exact_mod_cast of_decide_eq_true hc1) (by positivity)
  unfold qCosUpper
  have hiff : ((θ.num : ℚ) / θ.den ≤ 7 / 10) ↔ 10 * θ.num ≤ 7 * (θ.den : ℤ) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hθd) (by norm_num), mul_comm _ 10]
    exact_mod_cast Iff.rfl
  by_cases h7 : 10 * θ.num ≤ 7 * (θ.den : ℤ)
  · rw [ite_eq_left (hiff.mpr h7), ← zCosPolyScale_div hθd.ne', ← zCosErrScale_div hθd.ne',
      ← add_div, div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hrd)]
    rw [ite_eq_left h7] at hc2
    exact_mod_cast of_decide_eq_true hc2
  · rw [ite_eq_right (mt hiff.mp h7), hhalf, ← zCosPolyScale_div (by omega),
      ← zCosErrScale_div (by omega), ← add_div]
    rw [ite_eq_right h7] at hc2
    have hle : (2 * ((zCosPolyScale θ.num (2 * θ.den) : ℚ) + zCosErrScale θ.num) ^ 2 -
        (36288000 * ((2 * θ.den : ℕ) : ℚ) ^ 10) ^ 2) * (ρ_lo.den : ℚ) ≤
        (ρ_lo.num : ℚ) * (36288000 * ((2 * θ.den : ℕ) : ℚ) ^ 10) ^ 2 := by
      exact_mod_cast of_decide_eq_true hc2
    field_simp
    linarith

private def zToQ (s : ℚ) (p : List ℤ) : List ℚ :=
  p.map fun c : ℤ => (c : ℚ) * s

private def zPolyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: zPolyAdd p q

private def zPolyScale (c : ℤ) : List ℤ → List ℤ :=
  List.map (c * ·)

private def zPolyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, q => zPolyAdd (zPolyScale c q) (0 :: zPolyMul cs q)

private def zPolyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => zPolyMul p (zPolyPow p n)

private theorem zToQ_zPolyAdd (s : ℚ) (p q : List ℤ) :
    zToQ s (zPolyAdd p q) = qPolyAdd (zToQ s p) (zToQ s q) := by
  induction p generalizing q with
  | nil => simp [zToQ, zPolyAdd, qPolyAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [zToQ, zPolyAdd, qPolyAdd]
    | cons b q =>
      simp only [zPolyAdd, zToQ, List.map_cons, qPolyAdd, Int.cast_add, add_mul]
      exact congrArg _ (ih q)

private theorem zToQ_zPolyMul (s t : ℚ) (p q : List ℤ) :
    zToQ (s * t) (zPolyMul p q) = qPolyMul (zToQ s p) (zToQ t q) := by
  induction p with
  | nil => simp [zToQ, zPolyMul, qPolyMul]
  | cons c cs ih =>
    rw [zPolyMul, zToQ_zPolyAdd,
      show zToQ (s * t) (0 :: zPolyMul cs q) = 0 :: zToQ (s * t) (zPolyMul cs q) by simp [zToQ], ih]
    congr 1
    simp only [zToQ, zPolyScale, qPolyScale, List.map_map, Function.comp_def, Int.cast_mul]
    exact List.map_congr_left fun _ _ => by ring

private theorem zToQ_zPolyPow (s : ℚ) (p : List ℤ) (n : ℕ) :
    zToQ (s ^ n) (zPolyPow p n) = qPolyPow (zToQ s p) n := by
  induction n with
  | zero => simp [zToQ, zPolyPow, qPolyPow]
  | succ n ih => rw [pow_succ', zPolyPow, qPolyPow, ← ih, zToQ_zPolyMul]

private def oddLcm : ℕ → ℕ → ℕ
  | _, 0 => 1
  | d, n + 1 => Nat.lcm (d + 1) (oddLcm (d + 2) n)

private theorem oddLcm_pos (d n : ℕ) : 0 < oddLcm d n := by
  induction n generalizing d with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.lcm_pos (Nat.succ_pos d) (ih (d + 2))

private theorem dvd_oddLcm {d n j : ℕ} (hj : j < n) : d + 2 * j + 1 ∣ oddLcm d n := by
  induction n generalizing d j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => exact Nat.dvd_lcm_left _ _
    | succ j =>
      exact (show d + 2 * (j + 1) + 1 = d + 2 + 2 * j + 1 by omega ▸
        ih (d := d + 2) (j := j) (by omega)).trans (Nat.dvd_lcm_right _ _)

private def zExpOddPoly (m : ℕ) (an : ℤ) (ad : ℕ) : List ℤ :=
  let M := 2 * m + 1
  (List.range (M + 1)).map fun j =>
    (-an) ^ j * ((ad ^ (M - j) * (j + 1).ascFactorial (M - j) : ℕ) : ℤ)

private theorem zToQ_zExpOddPoly (m : ℕ) (an : ℤ) {ad : ℕ} (had : ad ≠ 0) :
    zToQ (1 / ((ad ^ (2 * m + 1) * (2 * m + 1).factorial : ℕ) : ℚ)) (zExpOddPoly m an ad) =
      qExpOddPoly m ((an : ℚ) / (ad : ℚ)) := by
  unfold zToQ zExpOddPoly qExpOddPoly
  rw [List.map_map, show 2 * m + 2 = (2 * m + 1) + 1 by omega]
  refine List.map_congr_left fun j hj => ?_
  have hjM : j ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  have hfact : ((2 * m + 1).factorial : ℚ) =
      (j.factorial : ℚ) * ((j + 1).ascFactorial (2 * m + 1 - j) : ℚ) := by
    exact_mod_cast (Nat.add_sub_of_le hjM ▸ (j.factorial_mul_ascFactorial (2 * m + 1 - j)).symm)
  have hpow : (ad : ℚ) ^ (2 * m + 1) = (ad : ℚ) ^ j * (ad : ℚ) ^ (2 * m + 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjM]
  have hpos := Nat.pos_of_ne_zero had
  have hrf := j.ascFactorial_pos (2 * m + 1 - j)
  simp only [Function.comp_apply, ← neg_div, div_pow]
  push_cast
  rw [hfact, hpow]
  field_simp

private def zInnerPoly (m : ℕ) (gn : ℤ) (gd : ℕ) : List ℤ :=
  let M := 2 * m + 1
  let ad := 2 * gd ^ 2
  let L := oddLcm 0 (M + 1)
  (List.range (M + 1)).map fun j =>
    gn * (-gn ^ 2) ^ j *
      ((ad ^ (M - j) * (j + 1).ascFactorial (M - j) * (L / (2 * j + 1)) : ℕ) : ℤ)

private theorem zToQ_zInnerPoly (m : ℕ) (gn : ℤ) {gd : ℕ} (hgd : gd ≠ 0) :
    zToQ (1 / ((gd * (2 * gd ^ 2) ^ (2 * m + 1) * (2 * m + 1).factorial *
        oddLcm 0 (2 * m + 2) : ℕ) : ℚ)) (zInnerPoly m gn gd) =
      qInnerPoly m ((gn : ℚ) / (gd : ℚ)) := by
  unfold zToQ zInnerPoly qInnerPoly
  dsimp only
  rw [List.map_map, show 2 * m + 2 = (2 * m + 1) + 1 by omega]
  set M := 2 * m + 1
  set ad := 2 * gd ^ 2
  set L := oddLcm 0 (M + 1)
  refine List.map_congr_left fun j hj => ?_
  simp only [Function.comp_apply]
  have hjM : j ≤ M := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  have hfact : (M.factorial : ℚ) = (j.factorial : ℚ) * ((j + 1).ascFactorial (M - j) : ℚ) := by
    exact_mod_cast (Nat.add_sub_of_le hjM ▸ (j.factorial_mul_ascFactorial (M - j)).symm)
  have hdvd : 2 * j + 1 ∣ L := by
    simpa only [Nat.zero_add] using dvd_oddLcm (d := 0) (List.mem_range.mp hj)
  set q := L / (2 * j + 1)
  have hodd : (L : ℚ) = ((2 * j + 1 : ℕ) : ℚ) * (q : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hpow : (ad : ℚ) ^ M = (ad : ℚ) ^ j * (ad : ℚ) ^ (M - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjM]
  have hgd_pos := Nat.pos_of_ne_zero hgd
  have had_ne : (ad : ℚ) ≠ 0 := by dsimp only [ad]; positivity
  have hrf : ((j + 1).ascFactorial (M - j) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (j.ascFactorial_pos _).ne'
  have hos : (q : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (oddLcm_pos 0 _) hdvd) (by omega)).ne'
  rw [show -(((gn : ℚ) / gd) ^ 2 / 2) = (-(gn : ℚ) ^ 2) / (ad : ℚ) by
    dsimp only [ad]
    push_cast
    field_simp, div_pow]
  change _ = _
  push_cast
  rw [hfact, hodd, hpow]
  push_cast
  field_simp

private def zEvalHom : List ℤ → ℤ → ℕ → ℤ × ℕ
  | [], _, _ => (0, 1)
  | c :: cs, un, ud =>
    let r := zEvalHom cs un ud
    (c * (ud : ℤ) * (r.2 : ℤ) + un * r.1, ud * r.2)

private theorem zEvalHom_spec (s : ℚ) (p : List ℤ) (un : ℤ) {ud : ℕ} (hud : ud ≠ 0) :
    (zEvalHom p un ud).2 ≠ 0 ∧
      qEval (zToQ s p) ((un : ℚ) / (ud : ℚ)) =
        s * ((zEvalHom p un ud).1 : ℚ) / ((zEvalHom p un ud).2 : ℚ) := by
  induction p with
  | nil => simp [zEvalHom, zToQ, qEval]
  | cons c cs ih =>
    obtain ⟨hr0, hreq⟩ := ih
    refine ⟨Nat.mul_ne_zero hud hr0, ?_⟩
    rw [zToQ, List.map_cons, ← zToQ, qEval, hreq, zEvalHom]
    have hudQ : (ud : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hud
    have hrQ : ((zEvalHom cs un ud).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    push_cast
    field_simp

private def checkExpOddNonneg (m : ℕ) (a B : ℚ) : Bool :=
  decide (0 ≤ (zEvalHom (zExpOddPoly m a.num a.den) (B.num ^ 2) (B.den ^ 2)).1)

private theorem qEval_qExpOddPoly_nonneg {m : ℕ} {a B : ℚ}
    (hc : checkExpOddNonneg m a B = true) :
    0 ≤ qEval (qExpOddPoly m a) (B ^ 2) := by
  rw [← Rat.num_div_den a, ← Rat.num_div_den B]
  obtain ⟨he0, hev⟩ := zEvalHom_spec
    (1 / ((a.den ^ (2 * m + 1) * (2 * m + 1).factorial : ℕ) : ℚ))
    (zExpOddPoly m a.num a.den) (B.num ^ 2) (pow_ne_zero 2 B.den_pos.ne')
  rw [← zToQ_zExpOddPoly m a.num a.den_pos.ne', div_pow, ← Int.cast_pow, ← Nat.cast_pow, hev]
  have h1 : (0 : ℚ) ≤ (zEvalHom (zExpOddPoly m a.num a.den) (B.num ^ 2) (B.den ^ 2)).1 := by
    exact_mod_cast of_decide_eq_true hc
  have h2 : 0 < ((zEvalHom (zExpOddPoly m a.num a.den) (B.num ^ 2) (B.den ^ 2)).2 : ℚ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero he0)
  positivity

private def zIntCoeffs (L : ℕ) : List ℤ → ℕ → List ℤ
  | [], _ => []
  | c :: cs, d => (c * ((L / (d + 1) : ℕ) : ℤ)) :: zIntCoeffs L cs (d + 2)

private theorem qIntOdd_eq_qEval (s : ℚ) (L : ℕ) (hL : L ≠ 0) (B : ℚ) (p : List ℤ) :
    ∀ d, oddLcm d p.length ∣ L →
      qIntOdd (zToQ s p) d B =
        B ^ (d + 1) * qEval (zToQ (s / (L : ℚ)) (zIntCoeffs L p d)) (B ^ 2) := by
  induction p with
  | nil => intro d _; simp [zToQ, qIntOdd, zIntCoeffs, qEval]
  | cons c cs ih =>
    intro d hdvd
    simp only [List.length_cons, oddLcm] at hdvd
    have hd1 : (d + 1) ∣ L := (Nat.dvd_lcm_left _ _).trans hdvd
    rw [zToQ, List.map_cons, ← zToQ, qIntOdd, ih (d + 2) ((Nat.dvd_lcm_right _ _).trans hdvd)]
    simp only [zIntCoeffs, zToQ, List.map_cons, qEval, Int.cast_mul, Int.cast_natCast]
    have hL_eq : ((L / (d + 1) : ℕ) : ℚ) * ((d : ℚ) + 1) = (L : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hd1
    have hdiv : ((L / (d + 1) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hL) hd1) (by omega)).ne'
    rw [← hL_eq, show d + 2 + 1 = d + 1 + 2 by omega, pow_add]
    field_simp
    ring

private def checkMomentLower (lo : ℚ) (d m_in m_out S_out : ℕ) (γ_lo B : ℚ) : Bool :=
  let lo_n := lo.num
  let lo_d := lo.den
  let gn := γ_lo.num
  let gd := γ_lo.den
  let bn := B.num
  let bd := B.den
  let sn : ℤ := 25066282747
  let sd : ℕ := 10 ^ 10
  let M_out := 2 * m_out + 1
  let ad_out := 2 * S_out
  let D_out : ℕ := ad_out ^ M_out * M_out.factorial
  let s_out_d : ℕ := D_out ^ S_out
  let M_in := 2 * m_in + 1
  let s_in_d : ℕ := gd * (2 * gd ^ 2) ^ M_in * M_in.factorial * oddLcm 0 (M_in + 1)
  let p_out := zPolyPow (zExpOddPoly m_out 1 ad_out) S_out
  let q_in := zInnerPoly m_in gn gd
  let prod_p := zPolyMul p_out (zPolyPow q_in d)
  let L := oddLcm d prod_p.length
  let main_ev := zEvalHom (zIntCoeffs L prod_p d) (bn ^ 2) (bd ^ 2)
  let main_num : ℤ := bn ^ (d + 1) * main_ev.1 * (sd : ℤ) ^ (d + 1)
  let main_den : ℤ := (s_out_d : ℤ) * (s_in_d : ℤ) ^ d * (L : ℤ) * (main_ev.2 : ℤ) *
    (bd : ℤ) ^ (d + 1) * sn ^ (d + 1)
  let q_ev := zEvalHom q_in (bn ^ 2) (bd ^ 2)
  let p_ev := zEvalHom (zExpOddPoly m_out 1 ad_out) (bn ^ 2) (bd ^ 2)
  let tail_num : ℤ := (bn * q_ev.1) ^ d * (sd : ℤ) ^ (d + 1) * (bn * (bd : ℤ)) * p_ev.1 ^ S_out
  let tail_den : ℤ := ((bd : ℤ) * (s_in_d : ℤ) * (q_ev.2 : ℤ)) ^ d * sn ^ (d + 1) *
    (bn ^ 2 + (bd : ℤ) ^ 2) * (s_out_d : ℤ) * (p_ev.2 : ℤ) ^ S_out
  let rhs_num : ℤ := 2 * (main_num * tail_den + tail_num * main_den)
  let rhs_den : ℤ := main_den * tail_den
  decide (lo_n * rhs_den ≤ rhs_num * (lo_d : ℤ))

private theorem le_qMomentLower_of_check {d m_in m_out S_out : ℕ} {lo γ_lo B : ℚ}
    (hS : 1 ≤ S_out) (hc : checkMomentLower lo d m_in m_out S_out γ_lo B = true) :
    lo ≤ qMomentLower d m_in m_out S_out γ_lo B sqrtTwoPiHi := by
  rw [← Rat.num_div_den lo, ← Rat.num_div_den γ_lo, ← Rat.num_div_den B,
    show sqrtTwoPiHi = ((25066282747 : ℤ) : ℚ) / ((10 ^ 10 : ℕ) : ℚ) by norm_num [sqrtTwoPiHi]]
  have hle := of_decide_eq_true hc
  set D_out : ℕ := (2 * S_out) ^ (2 * m_out + 1) * (2 * m_out + 1).factorial
  set s_in_d : ℕ := γ_lo.den * (2 * γ_lo.den ^ 2) ^ (2 * m_in + 1) *
    (2 * m_in + 1).factorial * oddLcm 0 (2 * m_in + 2)
  set q_in := zInnerPoly m_in γ_lo.num γ_lo.den
  set prod_p := zPolyMul (zPolyPow (zExpOddPoly m_out 1 (2 * S_out)) S_out) (zPolyPow q_in d)
  set L := oddLcm d prod_p.length
  have hD_pos : 0 < D_out := Nat.mul_pos (pow_pos (by omega) _) (2 * m_out + 1).factorial_pos
  have hs_in_pos : 0 < s_in_d := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos γ_lo.den_pos (pow_pos (by positivity) _))
    (2 * m_in + 1).factorial_pos) (oddLcm_pos 0 _)
  have hL_pos : 0 < L := oddLcm_pos d prod_p.length
  have hbd2 : B.den ^ 2 ≠ 0 := pow_ne_zero 2 B.den_pos.ne'
  have hp_exp : qExpOddPoly m_out (1 / (2 * (S_out : ℚ))) =
      zToQ (1 / (D_out : ℚ)) (zExpOddPoly m_out 1 (2 * S_out)) := by
    rw [show (1 : ℚ) / (2 * (S_out : ℚ)) = ((1 : ℤ) : ℚ) / ((2 * S_out : ℕ) : ℚ) by push_cast; rfl,
      ← zToQ_zExpOddPoly m_out 1 (by omega)]
  have hq_in_eq : qInnerPoly m_in ((γ_lo.num : ℚ) / γ_lo.den) = zToQ (1 / (s_in_d : ℚ)) q_in :=
    (zToQ_zInnerPoly m_in γ_lo.num γ_lo.den_pos.ne').symm
  have hprod_eq : qPolyMul (qPolyPow (qExpOddPoly m_out (1 / (2 * (S_out : ℚ)))) S_out)
      (qPolyPow (qInnerPoly m_in ((γ_lo.num : ℚ) / γ_lo.den)) d) =
      zToQ ((1 / ((D_out ^ S_out : ℕ) : ℚ)) * (1 / (s_in_d : ℚ)) ^ d) prod_p := by
    rw [hp_exp, hq_in_eq, ← zToQ_zPolyPow, ← zToQ_zPolyPow, ← zToQ_zPolyMul,
      one_div_pow, Nat.cast_pow]
  obtain ⟨hme0, hmev⟩ := zEvalHom_spec
    (((1 / ((D_out ^ S_out : ℕ) : ℚ)) * (1 / (s_in_d : ℚ)) ^ d) / L)
    (zIntCoeffs L prod_p d) (B.num ^ 2) hbd2
  obtain ⟨hqe0, hqev⟩ := zEvalHom_spec (1 / (s_in_d : ℚ)) q_in (B.num ^ 2) hbd2
  obtain ⟨hpe0, hpev⟩ := zEvalHom_spec (1 / (D_out : ℚ))
    (zExpOddPoly m_out 1 (2 * S_out)) (B.num ^ 2) hbd2
  have hme_pos := Nat.pos_of_ne_zero hme0
  have hqe_pos := Nat.pos_of_ne_zero hqe0
  have hpe_pos := Nat.pos_of_ne_zero hpe0
  have hlo_pos := lo.den_pos
  have hbd_pos := B.den_pos
  unfold qMomentLower
  dsimp only
  rw [hprod_eq, qIntOdd_eq_qEval _ L hL_pos.ne' _ prod_p d dvd_rfl,
    show (((B.num : ℚ) / B.den) ^ 2) = ((B.num ^ 2 : ℤ) : ℚ) / ((B.den ^ 2 : ℕ) : ℚ) by
      simp only [div_pow, Int.cast_pow, Nat.cast_pow],
    hmev, hq_in_eq, hqev, hp_exp, hpev]
  have hleQ : _ := (Int.cast_le (R := ℚ)).mpr hle
  simp only [div_pow, mul_pow, one_pow, Nat.cast_pow] at hleQ ⊢
  push_cast at hleQ ⊢
  field_simp
  refine le_of_mul_le_mul_right (a := (D_out : ℚ) ^ S_out * (s_in_d : ℚ) ^ d) ?_ (by positivity)
  convert hleQ using 1 <;> ring

/-! ### Algebraic bridges for `HyperEdgeBound` constructors -/

private theorem cast_mul_pred_eq {r k : ℕ} (hk : 1 ≤ k) :
    (r : ℝ) * ((k : ℝ) - 1) = ((r * (k - 1) : ℕ) : ℝ) := by
  rw [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]

private theorem twoStepCorr_eq {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) :
    twoStepCorr r k = 2 * √((r * (k - 1) : ℕ) : ℝ) / (((r * (k - 1) : ℕ) : ℝ) + 1) := by
  have hm_pos : 0 < ((r * (k - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  unfold twoStepCorr
  rw [cast_mul_pred_eq (by omega)]
  field_simp
  rw [sq_sqrt hm_pos.le]

private theorem le_twoStepCorr_and_lt_one {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) {s_lo : ℚ}
    (hs0 : 0 ≤ s_lo) (hsq : s_lo ^ 2 ≤ ((r * (k - 1) : ℕ) : ℚ)) :
    ((2 * s_lo / ((r * (k - 1) : ℕ) + 1) : ℚ) : ℝ) ≤ twoStepCorr r k ∧
      twoStepCorr r k < 1 := by
  rw [twoStepCorr_eq hr hk]
  set m : ℕ := r * (k - 1)
  have hm2 : 2 ≤ m := le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul hr (by omega))
  have hs_le : (s_lo : ℝ) ≤ √(m : ℝ) :=
    (le_sqrt (Rat.cast_nonneg.mpr hs0) (Nat.cast_nonneg m)).mpr (by exact_mod_cast hsq)
  refine ⟨by push_cast; gcongr, ?_⟩
  rw [div_lt_one (by positivity)]
  have h1 : 1 < √(m : ℝ) := (lt_sqrt zero_le_one).mpr (by cast_linarith only [hm2])
  nlinarith [sq_sqrt (Nat.cast_nonneg m), sq_pos_of_pos (sub_pos.mpr h1)]

private theorem coneMeanSq_and_coneCorr_eq {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) :
    coneMeanSq r k = (((r + 1 : ℚ) / (r * k) : ℚ) : ℝ) ∧
      coneCorr r k =
        (2 * √((r * (k - 1) : ℕ) : ℝ) + ((k : ℝ) - 2)) /
          (((r * (k - 1) : ℕ) : ℝ) + (k : ℝ) - 1) := by
  have hm_eq := cast_mul_pred_eq (r := r) (k := k) (by omega)
  have hm_pos : 0 < ((r * (k - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hk1_ne : ((k : ℝ) - 1) ≠ 0 := ne_of_gt (by cast_linarith only [hk])
  refine ⟨?_, ?_⟩
  · unfold coneMeanSq
    rw [hm_eq, div_pow, one_pow, sq_sqrt hm_pos.le, ← hm_eq]
    push_cast
    field_simp
  · unfold coneCorr
    rw [hm_eq]
    field_simp
    rw [sq_sqrt hm_pos.le]
    ring

private theorem mul_arccos_le_of_qCosUpper {k : ℕ} {θ ρ_lo a b : ℚ} {ρ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ2 : θ ≤ 2)
    (hcos : 0 ≤ qCosPoly (θ / 2) - qCosErr (θ / 2) ∧ qCosUpper θ ≤ ρ_lo)
    (hρ_lo : (ρ_lo : ℝ) ≤ ρ)
    (hp : (k : ℚ) / 2 * (θ / piLo) ≤ a * (k : ℕ) + b) :
    (k : ℝ) / (2 * π) * arccos ρ ≤ (a : ℝ) * (k : ℕ) + (b : ℝ) := by
  have harc := arccos_div_pi_le_of_qCosUpper hθ0 hθ2 hcos.1 hcos.2 hρ_lo
  calc (k : ℝ) / (2 * π) * arccos ρ = (k : ℝ) / 2 * (arccos ρ / π) := by ring
    _ ≤ (k : ℝ) / 2 * ((θ / piLo : ℚ) : ℝ) := mul_le_mul_of_nonneg_left harc (by positivity)
    _ ≤ (a : ℝ) * (k : ℕ) + (b : ℝ) := by
      simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_add] using
        Rat.cast_le (K := ℝ).mpr hp

private theorem hyperEdgeBound_pairwise_three_two {a b : ℚ} (hp : 1 / 6 ≤ a * (2 : ℕ) + b) :
    HyperEdgeBound 3 2 ((a : ℝ) * (2 : ℕ) + (b : ℝ)) := by
  refine HyperEdgeBound.pairwise ?_
  rw [twoStepCorr_eq (by decide) (by decide),
    show 2 * √((3 * (2 - 1) : ℕ) : ℝ) / (((3 * (2 - 1) : ℕ) : ℝ) + 1) = cos (π / 6) by
      rw [cos_pi_div_six]
      norm_num
      ring,
    arccos_cos (by positivity) (by linarith [pi_pos]),
    show ((2 : ℕ) : ℝ) / (2 * π) * (π / 6) = ((1 / 6 : ℚ) : ℝ) by
      push_cast
      field_simp]
  exact_mod_cast hp

private def checkPairwise (r k : ℕ) (s_lo θ a b : ℚ) : Bool :=
  checkCosBounds θ (2 * s_lo / ((r * (k - 1) : ℕ) + 1)) &&
    decide (2 ≤ r ∧ 2 ≤ k ∧ 0 ≤ s_lo ∧ s_lo ^ 2 ≤ ((r * (k - 1) : ℕ) : ℚ) ∧
      0 ≤ θ ∧ θ ≤ 2 ∧ (k : ℚ) / 2 * (θ / piLo) ≤ a * (k : ℕ) + b)

private theorem hyperEdgeBound_pairwise_of_check {r k : ℕ} {s_lo θ a b : ℚ}
    (hc : checkPairwise r k s_lo θ a b = true) :
    HyperEdgeBound r k ((a : ℝ) * (k : ℕ) + (b : ℝ)) := by
  simp only [checkPairwise, Bool.and_eq_true] at hc
  obtain ⟨hr, hk, hs0, hsq, hθ0, hθ2, hp⟩ := of_decide_eq_true hc.2
  exact HyperEdgeBound.pairwise <| mul_arccos_le_of_qCosUpper hθ0 hθ2 (cosBounds_of_check hc.1)
    (le_twoStepCorr_and_lt_one hr hk hs0 hsq).1 hp

private def checkStarCone (r k : ℕ) (s_lo s_hi θ a b : ℚ) : Bool :=
  let Q₀ : ℚ := (r + 1 : ℚ) / (r * k)
  checkCosBounds θ ((2 * s_lo + ((k : ℚ) - 2)) / (((r * (k - 1) : ℕ) : ℚ) + k - 1)) &&
    decide (2 ≤ r ∧ 3 ≤ k ∧ 0 ≤ s_lo ∧ s_lo ^ 2 ≤ ((r * (k - 1) : ℕ) : ℚ) ∧
      0 < s_hi ∧ ((r * (k - 1) : ℕ) : ℚ) ≤ s_hi ^ 2 ∧
      1 < Q₀ ^ 2 * ((r * (k - 1) : ℕ) : ℚ) ∧
      (Q₀ * s_hi - 1) ^ 2 < 4 * Q₀ ∧
      0 ≤ θ ∧ θ ≤ 2 ∧ (k : ℚ) / 2 * (θ / piLo) ≤ a * (k : ℕ) + b)

private theorem hyperEdgeBound_starCone_of_check {r k : ℕ} {s_lo s_hi θ a b : ℚ}
    (hc : checkStarCone r k s_lo s_hi θ a b = true) :
    HyperEdgeBound r k ((a : ℝ) * (k : ℕ) + (b : ℝ)) := by
  simp only [checkStarCone, Bool.and_eq_true] at hc
  obtain ⟨hr, hk, hs0, hsq_lo, hshi0, hsq_hi, hcone_lo, hcone_hi, hθ0, hθ2, hp⟩ :=
    of_decide_eq_true hc.2
  obtain ⟨hQ_eq, hC_eq⟩ := coneMeanSq_and_coneCorr_eq hr hk
  set m : ℕ := r * (k - 1)
  have hm_eq : (r : ℝ) * ((k : ℝ) - 1) = (m : ℝ) := cast_mul_pred_eq (by omega)
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  set Q₀ : ℚ := (r + 1 : ℚ) / (r * k)
  have hQ₀_pos : 0 < (Q₀ : ℝ) := Rat.cast_pos.mpr (div_pos (by positivity) (by positivity))
  refine HyperEdgeBound.starCone hk ?_ ?_ ?_
  · rw [hm_eq, hQ_eq, div_lt_iff₀ (sqrt_pos.mpr hm_pos)]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [one_pow, mul_pow, sq_sqrt hm_pos.le]
    cast_linarith [hcone_lo]
  · rw [hm_eq, hQ_eq]
    have hq_ge : 1 / (s_hi : ℝ) ≤ 1 / √(m : ℝ) := one_div_le_one_div_of_le (sqrt_pos.mpr hm_pos)
      (sqrt_le_iff.mpr ⟨Rat.cast_nonneg.mpr hshi0.le, by exact_mod_cast hsq_hi⟩)
    have hmul_lt : (Q₀ : ℝ) * (s_hi : ℝ) - 1 < 2 * √(Q₀ : ℝ) :=
      (abs_lt.mp (abs_lt_of_sq_lt_sq (by rw [mul_pow, sq_sqrt hQ₀_pos.le]; exact_mod_cast hcone_hi)
        (by positivity))).2
    have hshiR : 0 < (s_hi : ℝ) := Rat.cast_pos.mpr hshi0
    have hdiv := div_lt_div_of_pos_right hmul_lt hshiR
    rw [sub_div, mul_div_cancel_right₀ _ hshiR.ne'] at hdiv
    nlinarith [mul_le_mul_of_nonneg_right hq_ge (sqrt_nonneg (Q₀ : ℝ)),
      show 2 * √(Q₀ : ℝ) / (s_hi : ℝ) = 2 * (1 / (s_hi : ℝ)) * √(Q₀ : ℝ) by ring]
  · have hs_le : (s_lo : ℝ) ≤ √(m : ℝ) :=
      (le_sqrt (Rat.cast_nonneg.mpr hs0) hm_pos.le).mpr (by exact_mod_cast hsq_lo)
    refine mul_arccos_le_of_qCosUpper hθ0 hθ2 (cosBounds_of_check hc.1) ?_ hp
    rw [hC_eq]
    push_cast
    gcongr
    cast_linarith only [hk]

private def checkCap (r k : ℕ) (s_hi θ a b : ℚ) : Bool :=
  let c : ℚ := 4 * s_hi / (s_hi + 1) ^ 2
  checkCosBounds θ (((k : ℚ) * c - 1) / ((k : ℚ) - 1)) &&
    decide (2 ≤ r ∧ 3 ≤ k ∧ 1 ≤ s_hi ∧ ((r * (k - 1) : ℕ) : ℚ) ≤ s_hi ^ 2 ∧
      1 / 2 < c ∧ 0 ≤ θ ∧ θ ≤ 2 ∧
      (k : ℚ) / 2 * (θ / piLo) ≤ a * (k : ℕ) + b)

private theorem hyperEdgeBound_cap_of_check {r k : ℕ} {s_hi θ a b : ℚ}
    (hc : checkCap r k s_hi θ a b = true) :
    HyperEdgeBound r k ((a : ℝ) * (k : ℕ) + (b : ℝ)) := by
  simp only [checkCap, Bool.and_eq_true] at hc
  obtain ⟨hr, hk, hshi1, hsq_hi, hcap_gt, hθ0, hθ2, hp⟩ := of_decide_eq_true hc.2
  set m : ℕ := r * (k - 1)
  have hm1 : (1 : ℝ) ≤ √(m : ℝ) := (le_sqrt zero_le_one (Nat.cast_nonneg m)).mpr
    (by exact_mod_cast Nat.mul_pos (by omega : 0 < r) (by omega : 0 < k - 1))
  have hshiR1 : 1 ≤ (s_hi : ℝ) := by exact_mod_cast hshi1
  have hsm_le : √(m : ℝ) ≤ (s_hi : ℝ) := sqrt_le_iff.mpr ⟨by linarith, by exact_mod_cast hsq_hi⟩
  have hcap_ge : 4 * (s_hi : ℝ) / ((s_hi : ℝ) + 1) ^ 2 ≤ capSq r k := by
    unfold capSq
    rw [cast_mul_pred_eq (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsm_le)
      (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hm1 hshiR1))]
  refine HyperEdgeBound.cap (by cast_linarith only [hcap_gt, hcap_ge]) ?_
  have hρ_lo : ((((k : ℚ) * (4 * s_hi / (s_hi + 1) ^ 2) - 1) / ((k : ℚ) - 1) : ℚ) : ℝ) ≤
      capCorr r k := by
    unfold capCorr
    push_cast
    exact div_le_div_of_nonneg_right (by gcongr) (by cast_linarith only [hk])
  exact mul_arccos_le_of_qCosUpper hθ0 hθ2 (cosBounds_of_check hc.1) hρ_lo hp

private def checkSlepian (r k m_in m_out S_out : ℕ)
    (s_lo θ γ_lo B I4_lo I6_lo a b : ℚ) : Bool :=
  let ρ_lo : ℚ := 2 * s_lo / ((r * (k - 1) : ℕ) + 1)
  checkCosBounds θ ρ_lo &&
    checkExpOddNonneg m_in (γ_lo ^ 2 / 2) B &&
    checkExpOddNonneg m_out (1 / (2 * (S_out : ℚ))) B &&
    checkMomentLower I4_lo 4 m_in m_out S_out γ_lo B &&
    (if 6 ≤ k then checkMomentLower I6_lo 6 m_in m_out S_out γ_lo B else true) &&
    decide (2 ≤ r ∧ 4 ≤ k ∧ k ≤ 7 ∧ 1 ≤ S_out ∧ 0 < s_lo ∧
      s_lo ^ 2 ≤ ((r * (k - 1) : ℕ) : ℚ) ∧ 0 ≤ θ ∧ θ ≤ 2 ∧ 0 ≤ γ_lo ∧
      γ_lo ^ 2 * (1 - ρ_lo) ≤ ρ_lo ∧ 0 < B ∧
      1 - (1 / 2 ^ (k - 1) +
        2 * (k.choose 2 : ℚ) / 2 ^ (k - 2) * (1 / 4 - (θ / piLo) / 2) +
        2 * (k.choose 4 : ℚ) / 2 ^ (k - 4) * I4_lo +
        (if 6 ≤ k then 2 * (k.choose 6 : ℚ) / 2 ^ (k - 6) * I6_lo else 0)) ≤
          a * (k : ℕ) + b)

private theorem hyperEdgeBound_slepian_of_check {r k m_in m_out S_out : ℕ}
    {s_lo θ γ_lo B I4_lo I6_lo a b : ℚ}
    (hc : checkSlepian r k m_in m_out S_out s_lo θ γ_lo B I4_lo I6_lo a b = true) :
    HyperEdgeBound r k ((a : ℝ) * (k : ℕ) + (b : ℝ)) := by
  simp only [checkSlepian, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨hcos_b, hin_b⟩, hout_b⟩, hm4_b⟩, hm6_b⟩, hchk_b⟩ := hc
  obtain ⟨hr, hk4, hk7, hS, hs0, hsq, hθ0, hθ2, hγ0, hγ, hB, hp⟩ := of_decide_eq_true hchk_b
  have hcos := cosBounds_of_check hcos_b
  obtain ⟨hρ_lo, hρ_lt⟩ := le_twoStepCorr_and_lt_one hr (by omega) hs0.le hsq
  set ρ_lo_q : ℚ := 2 * s_lo / ((r * (k - 1) : ℕ) + 1)
  have hρ_pos : 0 < twoStepCorr r k :=
    (Rat.cast_pos.mpr (by dsimp only [ρ_lo_q]; positivity)).trans_le hρ_lo
  have hγR : (γ_lo : ℝ) ^ 2 * (1 - twoStepCorr r k) ≤ twoStepCorr r k :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hρ_lo 1) (sq_nonneg _)).trans
      ((by exact_mod_cast hγ : (γ_lo : ℝ) ^ 2 * (1 - (ρ_lo_q : ℝ)) ≤ ρ_lo_q).trans hρ_lo)
  have hsl := equicorrStraddle_le_of_poly hk4 hk7 hS hρ_pos hρ_lt
    (arccos_div_pi_le_of_qCosUpper hθ0 hθ2 hcos.1 hcos.2 hρ_lo) hγ0 hγR hB
    (by norm_num [sqrtTwoPiHi]) two_mul_pi_le_sq_sqrtTwoPiHi
    (qEval_qExpOddPoly_nonneg hin_b) (qEval_qExpOddPoly_nonneg hout_b)
  have hcert_le :
      qEquicorrUpperCert k m_in m_out S_out (θ / piLo) γ_lo B sqrtTwoPiHi ≤ a * (k : ℕ) + b := by
    unfold qEquicorrUpperCert
    have hm4 := mul_le_mul_of_nonneg_left (le_qMomentLower_of_check hS hm4_b)
      (by positivity : 0 ≤ 2 * (k.choose 4 : ℚ) / 2 ^ (k - 4))
    split_ifs at hp hm6_b ⊢
    · have hm6 := mul_le_mul_of_nonneg_left (le_qMomentLower_of_check hS hm6_b)
        (by positivity : 0 ≤ 2 * (k.choose 6 : ℚ) / 2 ^ (k - 6))
      linarith
    · linarith
  exact HyperEdgeBound.slepian (hsl.trans (by exact_mod_cast hcert_le))

/-! ### Data-driven edge checker and the six verified `HyperDualCert` theorems -/

/-- Rational witness for `HyperEdgeBound r k (a * k + b)` in one of the straddling regimes. -/
private inductive EdgeCert where
  | pairwise32
  | pairwise (s_lo θ : ℚ)
  | starCone (s_lo s_hi θ : ℚ)
  | cap (s_hi θ : ℚ)
  | slepian (m_in m_out S_out : ℕ) (s_lo θ γ_lo B I4_lo I6_lo : ℚ)

private def checkEdge (r k : ℕ) (a b : ℚ) : EdgeCert → Bool
  | .pairwise32 => decide (r = 3 ∧ k = 2 ∧ 1 / 6 ≤ a * (2 : ℕ) + b)
  | .pairwise s_lo θ => checkPairwise r k s_lo θ a b
  | .starCone s_lo s_hi θ => checkStarCone r k s_lo s_hi θ a b
  | .cap s_hi θ => checkCap r k s_hi θ a b
  | .slepian m_in m_out S_out s_lo θ γ_lo B I4_lo I6_lo =>
      checkSlepian r k m_in m_out S_out s_lo θ γ_lo B I4_lo I6_lo a b

private theorem hyperEdgeBound_of_check {r k : ℕ} {a b : ℚ} {e : EdgeCert}
    (hc : checkEdge r k a b e = true) :
    HyperEdgeBound r k ((a : ℝ) * (k : ℕ) + (b : ℝ)) := by
  cases e with
  | pairwise32 =>
    obtain ⟨rfl, rfl, hp⟩ := of_decide_eq_true hc
    exact hyperEdgeBound_pairwise_three_two hp
  | pairwise _ _ => exact hyperEdgeBound_pairwise_of_check hc
  | starCone _ _ _ => exact hyperEdgeBound_starCone_of_check hc
  | cap _ _ => exact hyperEdgeBound_cap_of_check hc
  | slepian _ _ _ _ _ _ _ _ _ => exact hyperEdgeBound_slepian_of_check hc

private def checkEdges (r : ℕ) (a b : ℚ) : ℕ → List EdgeCert → Bool
  | _, [] => true
  | k, e :: es => checkEdge r k a b e && checkEdges r a b (k + 1) es

private theorem hyperEdgeBound_of_checkEdges {r : ℕ} {a b : ℚ} {k₀ : ℕ} {es : List EdgeCert}
    (hc : checkEdges r a b k₀ es = true) :
    ∀ k, k₀ ≤ k → k < k₀ + es.length → HyperEdgeBound r k ((a : ℝ) * (k : ℕ) + (b : ℝ)) := by
  induction es generalizing k₀ with
  | nil =>
    intro _ _ _
    simp only [List.length_nil] at *
    omega
  | cons e es ih =>
    simp only [checkEdges, Bool.and_eq_true, List.length_cons] at hc ⊢
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk1 with rfl | hlt
    · exact hyperEdgeBound_of_check hc.1
    · exact ih hc.2 k hlt (by omega)

private def checkCert (r K₀ : ℕ) (a b : ℚ) (es : List EdgeCert) : Bool :=
  decide (es.length + 1 = K₀ ∧ 2 ≤ r ∧ 2 ≤ K₀ ∧ 0 < a ∧ 0 ≤ 2 * a + b ∧
    1 ≤ a * (K₀ + 1) + b ∧ 0 < (r + 1 : ℚ) * a + b ∧ max b (-a) < 1) &&
    checkEdges r a b 2 es

private theorem mkCert {r K₀ : ℕ} {a b : ℚ} (es : List EdgeCert)
    (hc : checkCert r K₀ a b es = true := by decide +kernel) :
    HyperDualCert r K₀ a b := by
  simp only [checkCert, Bool.and_eq_true] at hc
  obtain ⟨hlen, hr, hK₀, ha, h2, htail, hdenom, hnum⟩ := of_decide_eq_true hc.1
  refine ⟨hr, hK₀, ha, h2, htail, hdenom, hnum, fun k hk => ?_⟩
  rcases Finset.mem_Icc.mp hk with ⟨hk2, hkK⟩
  exact hyperEdgeBound_of_checkEdges hc.2 k hk2 (by omega)

private def starCone_r3_k3 : EdgeCert :=
  .starCone (122474487139 / 50000000000) (244948974279 / 100000000000) (9270307 / 12500000)

/-- Verified dual-LP certificate at `r = 3` (`K₀ = 6`). -/
theorem cert_r3_sheppard :
    HyperDualCert 3 6 (18389141 / 100000000 : ℚ) (-19757453 / 100000000 : ℚ) :=
  mkCert [
    .pairwise32,
    starCone_r3_k3,
    .cap 3 (21026727 / 25000000),
    .cap (173205080757 / 50000000000) (18062853 / 20000000),
    .cap (387298334621 / 100000000000) (47426207 / 50000000)]

/-- Verified dual-LP certificate at `r = 3` (`K₀ = 6`). -/
theorem cert_r3_slepian :
    HyperDualCert 3 6 (17970677 / 100000000 : ℚ) (-18502061 / 100000000 : ℚ) :=
  mkCert [
    .pairwise32,
    starCone_r3_k3,
    .slepian 4 2 2 3 (46364781 / 50000000) (11 / 9) 2 (17 / 1000) 0,
    .slepian 1 1 1 (346410161513 / 100000000000) (100872693 / 100000000) (106819 / 100000) (3 / 5)
      (12611397757 / 10000000000000) 0,
    .slepian 1 1 1 (19364916731 / 5000000000) (53271811 / 50000000) (96873 / 100000) (3 / 5)
      (8905614613 / 10000000000000) (400160759 / 10000000000000)]

/-- Verified dual-LP certificate at `r = 4` (`K₀ = 6`). -/
theorem cert_r4_sheppard :
    HyperDualCert 4 6 (19737623 / 100000000 : ℚ) (-18991953 / 100000000 : ℚ) :=
  mkCert [
    .pairwise 2 (64350151 / 100000000),
    .starCone (141421356237 / 50000000000) (11313708499 / 4000000000) (42119239 / 50000000),
    .starCone (346410161513 / 100000000000) (173205080757 / 50000000000) (11665817 / 12500000),
    .cap 4 (98843249 / 100000000),
    .cap (894427191 / 200000000) (102760211 / 100000000)]

/-- Verified dual-LP certificate at `r = 8` (`K₀ = 6`). -/
theorem cert_r8_slepian :
    HyperDualCert 8 6 (666667 / 4000000 : ℚ) (0 : ℚ) :=
  mkCert [
    .pairwise (141421356237 / 50000000000) (89112291 / 100000000),
    .starCone 4 4 (26179949 / 25000000),
    .slepian 3 3 2 (122474487139 / 25000000000) (116808089 / 100000000) (57 / 71) (5 / 2)
      (161 / 20000) 0,
    .slepian 1 1 1 (565685424949 / 100000000000) (15260733 / 12500000) (18057 / 25000) (3 / 5)
      (3011188201 / 10000000000000) 0,
    .slepian 1 1 1 (632455532033 / 100000000000) (15714567 / 12500000) (13359 / 20000) (3 / 5)
      (2239046637 / 10000000000000) (50687217 / 10000000000000)]

/-- Verified dual-LP certificate at `r = 16` (`K₀ = 6`). -/
theorem cert_r16_slepian :
    HyperDualCert 16 6 (4588373 / 50000000 : ℚ) (18096309 / 50000000 : ℚ) :=
  mkCert [
    .pairwise 4 (108083941 / 100000000),
    .starCone (565685424949 / 100000000000) (11313708499 / 2000000000) (12002041 / 10000000),
    .slepian 4 3 5 (692820323027 / 100000000000) (128410129 / 100000000) (1480 / 2357) (39 / 10)
      (22793381879 / 5000000000000) 0,
    .slepian 4 3 6 8 (33052161 / 25000000) (4 / 7) (21 / 5) (35556367833 / 10000000000000) 0,
    .slepian 1 1 1 (894427190999 / 100000000000) (13481147 / 10000000) (53239 / 100000) (3 / 5)
      (468300427 / 5000000000000) (6867393 / 5000000000000)]

/-- Verified dual-LP certificate at `r = 64` (`K₀ = 7`). -/
theorem cert_r64_slepian :
    HyperDualCert 64 7 (2318347 / 50000000 : ℚ) (16272637 / 25000000 : ℚ) :=
  mkCert [
    .pairwise 8 (66104337 / 50000000),
    .pairwise (565685424949 / 50000000000) (5577913 / 4000000),
    .slepian 1 1 1 (277128129211 / 20000000000) (142670897 / 100000000) (20473 / 50000) (3 / 5)
      (67244281 / 2000000000000) 0,
    .slepian 2 3 7 16 (144595881 / 100000000) (333 / 883) (47 / 10)
      (2035466543 / 2000000000000) 0,
    .slepian 2 3 7 (1788854381999 / 100000000000) (9119433 / 6250000) (17 / 48) (23 / 5)
      (4133382621 / 5000000000000) (56834371 / 1000000000000),
    .slepian 1 1 1 (979795897113 / 50000000000) (18360289 / 12500000) (6733 / 20000) (3 / 5)
      (155505707 / 10000000000000) (930741 / 10000000000000)]

end Cslib.Circuits.Frontier.Hypergraph
