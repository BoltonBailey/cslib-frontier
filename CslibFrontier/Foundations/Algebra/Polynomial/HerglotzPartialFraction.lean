/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Herglotz Partial-Fraction Representation for Rational Pick Functions

Implements the rational Herglotz partial-fraction representation theorem for quotients
`R / A` with split real roots `≤ -B_lo`, nonnegativity on `[0, ∞)`, and `Im ≤ 0` on `ℋ`.

## Main results

* `Cslib.RealStable.rational_herglotz_partial_fraction`: Herglotz representation
  `R(w) / A(w) = c₀ + ∑ α_l / (w + b_l)` with `c₀ ≥ 0`, `α_l > 0`, `b_l ≥ B_lo`, and exact
  derivative on `[-Δ, ∞)`.
-/

public section

namespace Cslib.RealStable

open Finset Filter Topology Polynomial Complex
open scoped BigOperators

section HerglotzPartialFraction

private theorem eq_prod_roots_of_monic_split {A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) :
    A = (A.roots.map fun r => Polynomial.X - Polynomial.C r).prod := by
  simpa only [hA.leadingCoeff, map_one, one_mul] using
    (Polynomial.splits_iff_card_roots.mpr hsplit).eq_prod_roots

private theorem hev_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  simpa only [Complex.coe_algebraMap] using
    Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := P) (x := x)

private theorem natDegree_map_ofReal (P : Polynomial ℝ) :
    (P.map (algebraMap ℝ ℂ)).natDegree = P.natDegree :=
  Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective P

private theorem map_deg_lt_ofReal {R₀ A : Polynomial ℝ}
    (hR0 : R₀ = 0 ∨ R₀.natDegree < A.natDegree) :
    R₀.map (algebraMap ℝ ℂ) = 0 ∨
      (R₀.map (algebraMap ℝ ℂ)).natDegree < (A.map (algebraMap ℝ ℂ)).natDegree :=
  hR0.imp (fun h => by simp [h]) (fun h => by simpa only [natDegree_map_ofReal] using h)

private theorem eval_prod_X_sub_C_pow_ne_zero {S : Finset ℝ} {e : ℝ → ℕ} {w : ℝ}
    (hw : ∀ r ∈ S, w ≠ r) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ e r).eval w ≠ 0 := by
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro r hr h0
  rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
  exact pow_ne_zero (e r) (sub_ne_zero.mpr (hw r hr)) h0

private theorem inv_pow_tendsto_zero {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun r : ℝ => ((r : ℂ) ^ d)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_zero] using
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : d ≠ 0)))

private theorem poly_eval_div_pow_tendsto (P : Polynomial ℂ) (u : ℂ) {d : ℕ}
    (hd : P.natDegree ≤ d) :
    Tendsto (fun r : ℝ => P.eval ((r : ℂ) * u) / (r : ℂ) ^ d) atTop (𝓝 (P.coeff d * u ^ d)) := by
  have heq : ∀ᶠ r : ℝ in atTop, P.eval ((r : ℂ) * u) / (r : ℂ) ^ d =
      ∑ i ∈ range (d + 1), P.coeff i * u ^ i * ((r : ℂ) ^ (d - i))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
    conv_lhs => rw [mul_pow, show (r : ℂ) ^ d = (r : ℂ) ^ i * (r : ℂ) ^ (d - i) by
      rw [← pow_add, Nat.add_sub_cancel' hid]]
    field_simp [hr0]
  rw [tendsto_congr' heq]
  have hsum : ∑ i ∈ range (d + 1), (if i = d then P.coeff d * u ^ d else 0) =
      P.coeff d * u ^ d := by simp
  rw [← hsum]
  refine tendsto_finsetSum _ fun i hi => ?_
  by_cases hid : i = d
  · subst hid
    simp
  · have hlt : 1 ≤ d - i := Nat.sub_pos_of_lt
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hi)) hid)
    simpa only [hid, ↓reduceIte, mul_zero] using
      tendsto_const_nhds.mul (inv_pow_tendsto_zero hlt)

private theorem poly_div_tendsto_zero {R₀ A : Polynomial ℂ} (hA : A.Monic)
    (hdeg : R₀ = 0 ∨ R₀.natDegree < A.natDegree) {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ => R₀.eval ((r : ℂ) * u) / A.eval ((r : ℂ) * u)) atTop (𝓝 0) := by
  rcases hdeg with rfl | hlt
  · simp
  · have hR := poly_eval_div_pow_tendsto R₀ u hlt.le
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul] at hR
    have hA_lim := poly_eval_div_pow_tendsto A u le_rfl
    rw [hA.coeff_natDegree, one_mul] at hA_lim
    have hdiv := hR.div hA_lim (pow_ne_zero A.natDegree hu)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hpow : (r : ℂ) ^ A.natDegree ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')
    simp only [Pi.div_apply]
    field_simp [hpow]

private theorem exists_im_pos_pow_im_pos {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    ∃ u : ℂ, 0 < u.im ∧ 0 < ((c : ℂ) * u ^ n).im ∧ 0 < ((-c : ℂ) * u⁻¹ ^ n).im := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmk : ∀ (θ : ℝ), 0 < θ → θ < Real.pi → 0 < c * Real.sin (n * θ) →
      ∃ u : ℂ, 0 < u.im ∧ 0 < ((c : ℂ) * u ^ n).im ∧ 0 < ((-c : ℂ) * u⁻¹ ^ n).im :=
    fun θ h0 hpi hsin => by
      refine ⟨Complex.exp ((θ : ℂ) * Complex.I), ?_, ?_, ?_⟩
      · rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_pos_of_pos_of_lt_pi h0 hpi
      · rw [← Complex.exp_natCast_mul, show (n : ℂ) * ((θ : ℂ) * Complex.I) =
            (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.exp_ofReal_mul_I_im]
        exact hsin
      · rw [← Complex.exp_neg, ← Complex.exp_natCast_mul,
          show (n : ℂ) * -((θ : ℂ) * Complex.I) =
            ((-(n * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          neg_zero, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg,
          neg_mul, neg_neg]
        exact hsin
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · refine hmk (3 * Real.pi / (2 * n)) (div_pos (by linarith [Real.pi_pos]) (by positivity))
      ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos])) ?_
    rw [show (n : ℝ) * (3 * Real.pi / (2 * n)) = Real.pi / 2 + Real.pi by field_simp; ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    linarith
  · refine hmk (Real.pi / (2 * n)) (div_pos Real.pi_pos (by positivity))
      (div_lt_self Real.pi_pos (by linarith)) ?_
    rw [show (n : ℝ) * (Real.pi / (2 * n)) = Real.pi / 2 by field_simp, Real.sin_pi_div_two]
    linarith

private theorem herglotz_ray_limit {Q R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hR0 : R₀ = 0 ∨ R₀.natDegree < A.natDegree) (hd1 : 1 ≤ Q.natDegree)
    {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ =>
      ((Q.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u) +
        (R₀.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u) /
          (A.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u)) / (r : ℂ) ^ Q.natDegree)
      atTop (𝓝 ((Q.leadingCoeff : ℂ) * u ^ Q.natDegree)) := by
  have hlim := (poly_eval_div_pow_tendsto (Q.map (algebraMap ℝ ℂ)) u
      (natDegree_map_ofReal Q).le).add
    ((poly_div_tendsto_zero (hA.map _) (map_deg_lt_ofReal hR0) hu).mul (inv_pow_tendsto_zero hd1))
  have hval : (Q.map (algebraMap ℝ ℂ)).coeff Q.natDegree * u ^ Q.natDegree + 0 * 0 =
      (Q.leadingCoeff : ℂ) * u ^ Q.natDegree := by
    simp only [Polynomial.coeff_map, Complex.coe_algebraMap, Polynomial.coeff_natDegree,
      mul_zero, add_zero]
  rw [hval] at hlim
  exact hlim.congr fun r => by ring

private theorem herglotz_quot_deg_zero {Q R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hR0 : R₀ = 0 ∨ R₀.natDegree < A.natDegree)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval x + R₀.eval x / A.eval x)
    (him : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((Q.map (algebraMap ℝ ℂ)).eval z +
        (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    Q.natDegree = 0 ∧ 0 ≤ Q.coeff 0 := by
  have hQ0 : Q.natDegree = 0 := by
    by_contra hd0
    have hd1 : 1 ≤ Q.natDegree := Nat.pos_of_ne_zero hd0
    let c := Q.leadingCoeff
    have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hd0
    have hex : ∃ u : ℂ, 0 < u.im ∧ 0 < ((c : ℂ) * u ^ Q.natDegree).im := by
      by_cases h1 : Q.natDegree = 1
      · refine ⟨Complex.I, by simp, ?_⟩
        rw [h1, pow_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, mul_one, zero_mul, add_zero]
        have hre := Complex.continuous_re.continuousAt.tendsto.comp
          (herglotz_ray_limit hA hR0 hd1 one_ne_zero)
        rw [show ((c : ℂ) * 1 ^ Q.natDegree).re = c by simp] at hre
        have hl : Tendsto (fun r : ℝ => (Q.eval r + R₀.eval r / A.eval r) / r) atTop (𝓝 c) :=
          hre.congr' (eventually_ge_atTop (1 : ℝ) |>.mono fun r _ => by
            simp only [Function.comp_apply, mul_one, h1, pow_one, hev_ofReal,
              ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re])
        have hnn : 0 ≤ c := ge_of_tendsto hl (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr =>
          div_nonneg (hpos r (by linarith)) (by linarith))
        exact lt_of_le_of_ne hnn hc_ne.symm
      · obtain ⟨u, hu_im, hpow, _⟩ := exists_im_pos_pow_im_pos (n := Q.natDegree) (by omega) hc_ne
        exact ⟨u, hu_im, hpow⟩
    obtain ⟨u, hu_im, hpow_im⟩ := hex
    have hu : u ≠ 0 := fun h => by simp [h] at hu_im
    have hlim := Complex.continuous_im.continuousAt.tendsto.comp
      (herglotz_ray_limit hA hR0 hd1 hu)
    have hnonpos : ∀ᶠ r : ℝ in atTop, (((Q.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u) +
        (R₀.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u) /
          (A.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u)) / (r : ℂ) ^ Q.natDegree).im ≤ 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hzim : 0 < ((r : ℂ) * u).im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        exact mul_pos hr hu_im
      rw [← Complex.ofReal_pow, Complex.div_ofReal_im]
      exact div_nonpos_of_nonpos_of_nonneg (him _ hzim).2 (pow_pos hr _).le
    dsimp only [Function.comp_def] at hlim
    linarith [le_of_tendsto hlim hnonpos]
  refine ⟨hQ0, ?_⟩
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
  have hlim : Tendsto (fun x : ℝ => Q.coeff 0 + R₀.eval x / A.eval x) atTop (𝓝 (Q.coeff 0)) := by
    have h1 := (tendsto_const_nhds (x := (Q.coeff 0 : ℂ))).add
      ((poly_div_tendsto_zero (hA.map _) (map_deg_lt_ofReal hR0) one_ne_zero).congr fun r => by
        rw [mul_one])
    simpa only [hev_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_add,
      Complex.ofReal_re, Function.comp_def, Complex.add_re, Complex.zero_re, add_zero] using
      Complex.continuous_re.continuousAt.tendsto.comp h1
  exact ge_of_tendsto hlim (eventually_ge_atTop (0 : ℝ) |>.mono fun x hx => by
    have hp := hpos x hx
    rwa [hQ_eq, Polynomial.eval_C] at hp)

private theorem prod_roots_toFinset_count (A : Polynomial ℝ) (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) :
    let S := A.roots.toFinset
    let A₁ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
    let D₀ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1)
    A = A₁ * D₀ ∧ A₁.natDegree = S.card ∧
      ∀ r ∈ S, A = (Polynomial.X - Polynomial.C r) ^ A.roots.count r *
        ((∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r')) *
          ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r') ^ (A.roots.count r' - 1)) := by
  intro S A₁ D₀
  have hmul : A₁ * D₀ = ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ A.roots.count r := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [← pow_succ', Nat.sub_add_cancel (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr))]
  have hcount : (A.roots.map fun r => Polynomial.X - Polynomial.C r).prod =
      ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ A.roots.count r := by
    simpa [S] using (Finset.prod_multiset_map_count A.roots fun r => Polynomial.X - Polynomial.C r)
  have hAeq : A = A₁ * D₀ := (eq_prod_roots_of_monic_split hA hsplit).trans (hcount.trans hmul.symm)
  have hA1deg : A₁.natDegree = S.card := by
    rw [Polynomial.natDegree_prod _ _ fun r _ => Polynomial.X_sub_C_ne_zero r]
    simp
  refine ⟨hAeq, hA1deg, fun r hr => ?_⟩
  have hm : 1 ≤ A.roots.count r := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
  conv_lhs =>
    rw [hAeq]
    dsimp only [A₁, D₀]
  rw [← Finset.mul_prod_erase S (fun x => Polynomial.X - Polynomial.C x) hr,
    ← Finset.mul_prod_erase S (fun x => (Polynomial.X - Polynomial.C x) ^ (A.roots.count x - 1)) hr,
    mul_mul_mul_comm, ← pow_succ', Nat.sub_add_cancel hm]

private theorem herglotz_pole_limit {c₀ : ℝ} {R₀ A R₁ B : Polynomial ℝ} {r₀ : ℝ} {j m : ℕ}
    (hR0 : R₀ = (Polynomial.X - Polynomial.C r₀) ^ j * R₁)
    (hA : A = (Polynomial.X - Polynomial.C r₀) ^ m * B) (hjm : j < m)
    (hB0 : B.eval r₀ ≠ 0) (u : ℂ) (hu : u ≠ 0) :
    Tendsto (fun ε : ℝ => (ε : ℂ) ^ (m - j) * (c₀ +
      (R₀.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u) /
      (A.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u)))
      (𝓝[>] (0 : ℝ)) (𝓝 (((R₁.eval r₀ / B.eval r₀ : ℝ) : ℂ) * u⁻¹ ^ (m - j))) := by
  let R₁C := R₁.map (algebraMap ℝ ℂ)
  let BC := B.map (algebraMap ℝ ℂ)
  have hofReal := Complex.continuous_ofReal.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  have hz_lim : Tendsto (fun ε : ℝ => (r₀ : ℂ) + (ε : ℂ) * u) (𝓝[>] 0) (𝓝 (r₀ : ℂ)) := by
    simpa only [Complex.ofReal_zero, zero_mul, add_zero] using
      (tendsto_const_nhds (x := (r₀ : ℂ))).add (hofReal.tendsto.mul tendsto_const_nhds)
  have hev_lim : ∀ P : Polynomial ℝ,
      Tendsto (fun ε : ℝ => (P.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u))
        (𝓝[>] 0) (𝓝 ((P.eval r₀ : ℝ) : ℂ)) := fun P => by
    simpa only [Function.comp_def, hev_ofReal] using
      (P.map (algebraMap ℝ ℂ)).continuous.continuousAt.tendsto.comp hz_lim
  have hc₀ : Tendsto (fun ε : ℝ => (ε : ℂ) ^ (m - j) * (c₀ : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, zero_pow (by omega : m - j ≠ 0), zero_mul] using
      (hofReal.tendsto.pow (m - j)).mul_const (c₀ : ℂ)
  have hlim : Tendsto (fun ε : ℝ => (ε : ℂ) ^ (m - j) * (c₀ : ℂ) +
      (R₁C.eval ((r₀ : ℂ) + (ε : ℂ) * u) / BC.eval ((r₀ : ℂ) + (ε : ℂ) * u)) * u⁻¹ ^ (m - j))
      (𝓝[>] 0) (𝓝 (((R₁.eval r₀ / B.eval r₀ : ℝ) : ℂ) * u⁻¹ ^ (m - j))) := by
    simpa only [Pi.div_apply, ← Complex.ofReal_div, zero_add] using hc₀.add
      (((hev_lim R₁).div (hev_lim B) (Complex.ofReal_ne_zero.mpr hB0)).mul_const (u⁻¹ ^ (m - j)))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  rw [hR0, hA, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Complex.coe_algebraMap, add_sub_cancel_left]
  rw [show ((ε : ℂ) * u) ^ m = (ε : ℂ) ^ (m - j) * u ^ (m - j) * ((ε : ℂ) * u) ^ j by
      rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hjm.le]]
  change _ = (ε : ℂ) ^ (m - j) * (↑c₀ + (((ε : ℂ) * u) ^ j * R₁C.eval _) /
    ((ε : ℂ) ^ (m - j) * u ^ (m - j) * ((ε : ℂ) * u) ^ j * BC.eval _))
  rw [mul_add, inv_pow]
  by_cases hBc : BC.eval ((r₀ : ℂ) + (ε : ℂ) * u) = 0
  · simp [hBc]
  · field_simp [pow_ne_zero (m - j) hε0, pow_ne_zero (m - j) hu,
      pow_ne_zero j (mul_ne_zero hε0 hu), hBc]

private theorem herglotz_pole_im_nonpos {c₀ : ℝ} {R₀ A R₁ B : Polynomial ℝ} {r₀ : ℝ} {j m : ℕ}
    (hR0 : R₀ = (Polynomial.X - Polynomial.C r₀) ^ j * R₁)
    (hA : A = (Polynomial.X - Polynomial.C r₀) ^ m * B) (hjm : j < m)
    (hB0 : B.eval r₀ ≠ 0)
    (him : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0)
    {u : ℂ} (hu_im : 0 < u.im) :
    (((R₁.eval r₀ / B.eval r₀ : ℝ) : ℂ) * u⁻¹ ^ (m - j)).im ≤ 0 := by
  have hu : u ≠ 0 := fun h => by simp [h] at hu_im
  have hlim := Complex.continuous_im.continuousAt.tendsto.comp
    (herglotz_pole_limit (c₀ := c₀) hR0 hA hjm hB0 u hu)
  have hnonpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, ((ε : ℂ) ^ (m - j) * (c₀ +
      (R₀.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u) /
      (A.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u))).im ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hzim : 0 < ((r₀ : ℂ) + (ε : ℂ) * u).im := by
      rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hε hu_im
    rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_pos hε _).le (him _ hzim).2
  exact le_of_tendsto hlim hnonpos

private theorem herglotz_pole_order_le_one {c₀ : ℝ} {R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (hR0 : R₀ ≠ 0)
    (him : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ A.roots) :
    let m := A.roots.count r₀
    m - 1 ≤ R₀.rootMultiplicity r₀ ∧
    ∀ B R₁ : Polynomial ℝ, A = (Polynomial.X - Polynomial.C r₀) ^ m * B → B.eval r₀ ≠ 0 →
      R₀ = (Polynomial.X - Polynomial.C r₀) ^ (m - 1) * R₁ → 0 ≤ R₁.eval r₀ / B.eval r₀ := by
  intro m
  have hm1 : 1 ≤ m := Multiset.count_pos.mpr hr₀
  have hAB₀ := (prod_roots_toFinset_count A hA hsplit).2.2 r₀ (Multiset.mem_toFinset.mpr hr₀)
  have hB₀0 : ((∏ r' ∈ A.roots.toFinset.erase r₀, (Polynomial.X - Polynomial.C r')) *
      ∏ r' ∈ A.roots.toFinset.erase r₀, (Polynomial.X - Polynomial.C r') ^
        (A.roots.count r' - 1)).eval r₀ ≠ 0 := by
    rw [Polynomial.eval_mul]
    have hne : ∀ r' ∈ A.roots.toFinset.erase r₀, r₀ ≠ r' := fun r' hr' =>
      (Finset.ne_of_mem_erase hr').symm
    exact mul_ne_zero
      (by simpa only [pow_one] using eval_prod_X_sub_C_pow_ne_zero (e := fun _ => 1) hne)
      (eval_prod_X_sub_C_pow_ne_zero hne)
  let j := R₀.rootMultiplicity r₀
  obtain ⟨R₁₀, hR₁₀_eq, hR₁₀_nd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd R₀ hR0 r₀
  have hR₁₀_ev : R₁₀.eval r₀ ≠ 0 := fun h => hR₁₀_nd (Polynomial.dvd_iff_isRoot.mpr h)
  have hjm : m - 1 ≤ j := by
    by_contra hlt
    push Not at hlt
    set α := R₁₀.eval r₀ / _
    have hα : α ≠ 0 := div_ne_zero hR₁₀_ev hB₀0
    obtain ⟨u, hu_im, _, hpow_im⟩ :=
      exists_im_pos_pow_im_pos (by omega : 2 ≤ m - j) (neg_ne_zero.mpr hα)
    rw [Complex.ofReal_neg, neg_neg] at hpow_im
    linarith [herglotz_pole_im_nonpos hR₁₀_eq hAB₀ (by omega) hB₀0 him hu_im]
  refine ⟨hjm, fun B R₁ hAB hB0 hR₁ => ?_⟩
  have hle := herglotz_pole_im_nonpos hR₁ hAB (by omega : m - 1 < m) hB0 him
    (by simp : 0 < Complex.I.im)
  rw [show m - (m - 1) = 1 by omega, pow_one, inv_I] at hle
  simp only [Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_neg, mul_one, mul_zero, add_zero] at hle
  linarith

private theorem lagrange_interp_finset (S : Finset ℝ) {R₂ : Polynomial ℝ}
    (hdeg : R₂ = 0 ∨ R₂.natDegree < S.card) :
    R₂ = ∑ r ∈ S, Polynomial.C (R₂.eval r / ∏ r' ∈ S.erase r, (r - r')) *
      ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r') := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rcases hdeg with rfl | hlt <;> simp_all
  let L (r : ℝ) := ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r')
  let P := ∑ r ∈ S, Polynomial.C (R₂.eval r / (L r).eval r) * L r
  have hL_ev (r : ℝ) : (L r).eval r = ∏ r' ∈ S.erase r, (r - r') := by
    simp [L, Polynomial.eval_prod]
  rw [show (∑ r ∈ S, Polynomial.C (R₂.eval r / ∏ r' ∈ S.erase r, (r - r')) * L r) = P from
    sum_congr rfl fun r _ => by rw [hL_ev r]]
  by_contra hne
  have hD0 : R₂ - P ≠ 0 := sub_ne_zero.mpr hne
  have hPdeg : P.natDegree < S.card := (Polynomial.natDegree_sum_le S _).trans_lt <|
    (Finset.sup_lt_iff hS.card_pos).mpr fun r hr => ((Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le _ _).trans_eq (by
        simp [Finset.card_erase_of_mem hr]))).trans_lt (Nat.sub_lt hS.card_pos one_pos)
  have hlt : (R₂ - P).natDegree < S.card := (Polynomial.natDegree_sub_le _ _).trans_lt
    (hdeg.elim (fun h0 => by simpa [h0] using hPdeg) (fun hr => max_lt hr hPdeg))
  have hsub : S.val ⊆ (R₂ - P).roots := fun r hr => by
    have hrS : r ∈ S := Finset.mem_def.mpr hr
    rw [Polynomial.mem_roots hD0, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero,
      Polynomial.eval_finsetSum, Finset.sum_eq_single r _ (fun h => absurd hrS h)]
    · have hLr0 : (L r).eval r ≠ 0 := by
        simpa only [L, pow_one] using eval_prod_X_sub_C_pow_ne_zero (e := fun _ => 1)
          (fun r' hr' => (Finset.ne_of_mem_erase hr').symm)
      simp [div_mul_cancel₀ _ hLr0]
    · intro r' _ hne'
      have h0 : (L r').eval r = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne'.symm, hrS⟩) (by simp)
      simp [h0]
  have hcard : S.card ≤ (R₂ - P).roots.card := Multiset.card_le_card
    (Multiset.le_iff_subset S.nodup |>.mpr hsub)
  have hroots := Polynomial.card_roots' (R₂ - P)
  omega

private theorem herglotz_res_nonneg {c₀ : ℝ} {R₀ A D₀ R₂ : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (hR0 : R₀ ≠ 0) (hR0eq : R₀ = D₀ * R₂)
    (him₀ : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0)
    (hAfac : ∀ r ∈ A.roots.toFinset, A = (Polynomial.X - Polynomial.C r) ^ A.roots.count r *
      ((∏ r' ∈ A.roots.toFinset.erase r, (Polynomial.X - Polynomial.C r')) *
        ∏ r' ∈ A.roots.toFinset.erase r, (Polynomial.X - Polynomial.C r') ^ (A.roots.count r' - 1)))
    (hD0 : D₀ = ∏ r ∈ A.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1)) :
    ∀ r ∈ A.roots.toFinset, 0 ≤ R₂.eval r / ∏ r' ∈ A.roots.toFinset.erase r, (r - r') := by
  intro r hr
  let S := A.roots.toFinset
  let P_r := ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r')
  let Q_r := ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r') ^ (A.roots.count r' - 1)
  have hne : ∀ r' ∈ S.erase r, r ≠ r' := fun r' hr' => (Finset.ne_of_mem_erase hr').symm
  have hQr0 : Q_r.eval r ≠ 0 := eval_prod_X_sub_C_pow_ne_zero hne
  have hPr0 : P_r.eval r ≠ 0 := by
    simpa only [pow_one] using eval_prod_X_sub_C_pow_ne_zero (e := fun _ => 1) hne
  have hR1 : R₀ = (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1) * (Q_r * R₂) := by
    rw [hR0eq, hD0, show ∏ x ∈ S, (Polynomial.X - Polynomial.C x) ^ (A.roots.count x - 1) =
      (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1) * Q_r from
        (Finset.mul_prod_erase S _ hr).symm]
    ring
  simpa only [P_r, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, mul_comm (Q_r.eval r),
    mul_div_mul_right _ _ hQr0] using
      (herglotz_pole_order_le_one hA hsplit hR0 him₀ (Multiset.mem_toFinset.mp hr)).2
        (P_r * Q_r) (Q_r * R₂) (hAfac r hr) (by simp [hPr0, hQr0]) hR1

private theorem eval_div_of_herglotz {c₀ : ℝ} {R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (hdeg : R₀ = 0 ∨ R₀.natDegree < A.natDegree)
    {B_lo : ℝ} (hroots : ∀ r ∈ A.roots, r ≤ -B_lo)
    (him₀ : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    ∃ S_pos : Finset ℝ, ∃ res : ℝ → ℝ,
      (∀ r ∈ S_pos, 0 < res r ∧ r ≤ -B_lo) ∧
      ∀ w : ℝ, (∀ r ∈ A.roots, w ≠ r) →
        R₀.eval w / A.eval w = ∑ r ∈ S_pos, res r / (w - r) := by
  by_cases hR0 : R₀ = 0
  · exact ⟨∅, 0, by simp, fun w _ => by simp [hR0]⟩
  have hdeg_lt0 : R₀.natDegree < A.natDegree := hdeg.resolve_left hR0
  let S := A.roots.toFinset
  let A₁ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  let D₀ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1)
  obtain ⟨hAeq, hA1deg, hAfac⟩ := prod_roots_toFinset_count A hA hsplit
  have hD0_dvd : D₀ ∣ R₀ := Finset.prod_dvd_of_coprime
    (fun r₁ _ r₂ _ hne =>
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow)
    fun r hr => (pow_dvd_pow _ (herglotz_pole_order_le_one hA hsplit hR0 him₀
      (Multiset.mem_toFinset.mp hr)).1).trans (Polynomial.pow_rootMultiplicity_dvd R₀ r)
  obtain ⟨R₂, hR0eq⟩ := hD0_dvd
  have hD0m : D₀.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ =>
    (Polynomial.monic_X_sub_C r).pow _
  have hA1m : A₁.Monic := Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r
  have hR2_ne : R₂ ≠ 0 := fun h => hR0 (by simp [hR0eq, h])
  have hdeg_lt : R₂.natDegree < S.card := by
    have hR0d := Polynomial.natDegree_mul hD0m.ne_zero hR2_ne
    have hAd := Polynomial.natDegree_mul hA1m.ne_zero hD0m.ne_zero
    rw [← hR0eq] at hR0d
    change A₁.natDegree = S.card at hA1deg
    rw [← hAeq, hA1deg] at hAd
    omega
  let res : ℝ → ℝ := fun r => R₂.eval r / ∏ r' ∈ S.erase r, (r - r')
  have hres_nn : ∀ r ∈ S, 0 ≤ res r :=
    herglotz_res_nonneg hA hsplit hR0 hR0eq him₀ hAfac rfl
  have hR2_interp := lagrange_interp_finset S (Or.inr hdeg_lt)
  refine ⟨S.filter (fun r => 0 < res r), res, fun r hr =>
    ⟨(Finset.mem_filter.mp hr).2, hroots r (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)⟩,
    fun w hw => ?_⟩
  have hne_w : ∀ r ∈ S, w ≠ r := fun r hr => hw r (Multiset.mem_toFinset.mp hr)
  have hA1w : A₁.eval w ≠ 0 := by
    simpa only [A₁, pow_one] using eval_prod_X_sub_C_pow_ne_zero (e := fun _ => 1) hne_w
  have hD0w : D₀.eval w ≠ 0 := eval_prod_X_sub_C_pow_ne_zero hne_w
  calc R₀.eval w / A.eval w
      = R₂.eval w / A₁.eval w := by
        rw [hR0eq, hAeq, Polynomial.eval_mul, Polynomial.eval_mul]
        dsimp only [D₀, A₁] at hD0w ⊢
        rw [mul_comm (eval w _), mul_div_mul_right _ _ hD0w]
    _ = ∑ r ∈ S, (res r * ∏ r' ∈ S.erase r, (w - r')) / A₁.eval w := by
        conv_lhs => rw [hR2_interp]
        rw [Polynomial.eval_finsetSum, Finset.sum_div]
        exact sum_congr rfl fun r _ => by simp [res, Polynomial.eval_prod]
    _ = ∑ r ∈ S, res r / (w - r) := sum_congr rfl fun r hr => by
        have hfac : A₁.eval w = (w - r) * ∏ r' ∈ S.erase r, (w - r') := by
          conv_lhs => rw [show A₁ = (Polynomial.X - Polynomial.C r) *
            ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r') from
              (Finset.mul_prod_erase S (fun x => Polynomial.X - Polynomial.C x) hr).symm]
          simp [Polynomial.eval_prod]
        have hwr : w - r ≠ 0 := sub_ne_zero.mpr (hw r (Multiset.mem_toFinset.mp hr))
        have hPer : (∏ r' ∈ S.erase r, (w - r')) ≠ 0 := right_ne_zero_of_mul (hfac ▸ hA1w)
        rw [hfac]
        field_simp [hwr, hPer]
    _ = ∑ r ∈ S.filter (fun r => 0 < res r), res r / (w - r) :=
        (Finset.sum_filter_of_ne fun r hr hne =>
          (hres_nn r hr).lt_of_ne' fun h0 => hne (by rw [h0, zero_div])).symm

private theorem rational_herglotz_quot_const {A R : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree)
    (hroots : ∀ r ∈ A.roots, r < 0)
    (hpos_ge0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x / A.eval x)
    (him_uh : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    let R₀ := R %ₘ A; let c₀ := (R /ₘ A).coeff 0
    0 ≤ c₀ ∧ (R₀ = 0 ∨ R₀.natDegree < A.natDegree) ∧
      (∀ x : ℝ, (∀ r ∈ A.roots, r < x) → R.eval x / A.eval x = c₀ + R₀.eval x / A.eval x) ∧
      (∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
        ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z /
          (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) := by
  let Q := R /ₘ A; let R₀ := R %ₘ A
  have hQR : R₀ + A * Q = R := Polynomial.modByMonic_add_div R A
  have hR0_deg : R₀ = 0 ∨ R₀.natDegree < A.natDegree := by
    by_cases hA0 : A.natDegree = 0
    · left; simp [R₀, Polynomial.eq_one_of_monic_natDegree_zero hA hA0]
    · right; exact Polynomial.natDegree_modByMonic_lt R hA (fun h1 => hA0 (by simp [h1]))
  have hA_pos (x : ℝ) (hx : ∀ r ∈ A.roots, r < x) : 0 < A.eval x := by
    rw [eq_prod_roots_of_monic_split hA hsplit, Polynomial.eval_multiset_prod]
    exact Multiset.prod_pos fun f hf => by
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hf
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hg
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      linarith [hx r hr]
  have heq_sum (z : ℂ) (hz : (A.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
      (R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z =
      (Q.map (algebraMap ℝ ℂ)).eval z +
        (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z := by
    rw [← hQR, add_comm R₀, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
      Polynomial.eval_mul]; field_simp [hz]
  have heq_real (x : ℝ) (hx : ∀ r ∈ A.roots, r < x) :
      R.eval x / A.eval x = Q.eval x + R₀.eval x / A.eval x := by
    rw [← hQR, add_comm R₀, Polynomial.eval_add, Polynomial.eval_mul]
    field_simp [(hA_pos x hx).ne']
  obtain ⟨hQ0, hc₀⟩ := herglotz_quot_deg_zero hA hR0_deg
    (fun x hx => by rw [← heq_real x (fun r hr => by linarith [hroots r hr])]; exact hpos_ge0 x hx)
    (fun z hz => ⟨(him_uh z hz).1, by rw [← heq_sum z (him_uh z hz).1]; exact (him_uh z hz).2⟩)
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
  refine ⟨hc₀, hR0_deg, fun x hx => ?_, fun z hz => ⟨(him_uh z hz).1, ?_⟩⟩
  · rw [heq_real x hx]; nth_rw 1 [hQ_eq]; simp [Q, R₀]
  · have h := (him_uh z hz).2
    rwa [heq_sum z (him_uh z hz).1, hQ_eq, Polynomial.map_C, Polynomial.eval_C,
      Complex.coe_algebraMap] at h

private theorem map_eval_ne_zero_of_split {A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) {z : ℂ} (hz : 0 < z.im) :
    (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [eq_prod_roots_of_monic_split hA hsplit, Polynomial.map_multiset_prod, Multiset.map_map,
    Polynomial.eval_multiset_prod, Multiset.map_map]
  intro h0
  obtain ⟨r, -, hfz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  have him := congrArg Complex.im hfz
  simp only [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap,
    Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
  linarith

/-- **Herglotz partial-fraction representation** for rational Pick functions with split negative
denominator roots. -/
theorem rational_herglotz_partial_fraction {A R : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) {B_lo Δ : ℝ} (hB_lo : Δ < B_lo)
    (hroots : ∀ r ∈ A.roots, r ≤ -B_lo) (hB_pos : 0 < B_lo)
    (hpos_ge0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x / A.eval x)
    (him_uh : ∀ z : ℂ, 0 < z.im →
      ((R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    ∃ (c₀ : ℝ) (k : ℕ) (α b : Fin k → ℝ), 0 ≤ c₀ ∧
      (∀ l : Fin k, 0 < α l ∧ B_lo ≤ b l) ∧
      (∀ w : ℝ, -Δ ≤ w →
        R.eval w / A.eval w = c₀ + ∑ l : Fin k, α l / (w + b l) ∧
        HasDerivAt (fun x => R.eval x / A.eval x) (-∑ l : Fin k, α l / (w + b l) ^ 2) w) := by
  let R₀ := R %ₘ A
  let c₀ := (R /ₘ A).coeff 0
  have him_pair : ∀ z : ℂ, 0 < z.im → (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0 := fun z hz =>
    ⟨map_eval_ne_zero_of_split hA hsplit hz, him_uh z hz⟩
  obtain ⟨hc₀, hR0_deg, heq_real, him₀⟩ :=
    rational_herglotz_quot_const hA hsplit (fun r hr => by linarith [hroots r hr]) hpos_ge0 him_pair
  obtain ⟨S_pos, res, hres, hR0_sum⟩ := eval_div_of_herglotz hA hsplit hR0_deg hroots him₀
  let e := S_pos.equivFin.symm
  let α : Fin S_pos.card → ℝ := fun l => res (e l)
  let b : Fin S_pos.card → ℝ := fun l => -(e l : ℝ)
  refine ⟨c₀, S_pos.card, α, b, hc₀, fun l =>
    ⟨(hres _ (e l).property).1, by linarith [(hres _ (e l).property).2]⟩, fun w hw => ?_⟩
  have hsum_eq (x : ℝ) (hx : -B_lo < x) :
      R.eval x / A.eval x = c₀ + ∑ l : Fin S_pos.card, α l / (x + b l) := by
    rw [heq_real x (fun r hr => by linarith [hroots r hr]),
      hR0_sum x fun r hr heq => by linarith [hroots r hr],
      ← Finset.sum_coe_sort S_pos, ← Equiv.sum_comp e]
    simp only [c₀, α, b, sub_eq_add_neg]
  refine ⟨hsum_eq w (by linarith), ?_⟩
  have hfun : (fun x : ℝ => R.eval x / A.eval x) =ᶠ[𝓝 w]
      fun x => c₀ + ∑ l : Fin S_pos.card, α l / (x + b l) :=
    Filter.Eventually.mono (Ioi_mem_nhds (by linarith : -B_lo < w)) fun _ hx =>
      hsum_eq _ (Set.mem_Ioi.mp hx)
  have hderiv_each (l : Fin S_pos.card) :
      HasDerivAt (fun x : ℝ => α l / (x + b l)) (-(α l / (w + b l) ^ 2)) w := by
    have hne : w + b l ≠ 0 := by
      dsimp only [b]
      linarith [(hres _ (e l).property).2]
    simpa only [zero_mul, zero_sub, mul_one, neg_div] using
      (hasDerivAt_const w (α l)).fun_div ((hasDerivAt_id' w).add_const (b l)) hne
  simpa [Finset.sum_neg_distrib] using ((hasDerivAt_const w c₀).add
    (HasDerivAt.fun_sum fun l _ => hderiv_each l)).congr_of_eventuallyEq hfun

end HerglotzPartialFraction

end Cslib.RealStable
