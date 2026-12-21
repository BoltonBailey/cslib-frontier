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

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity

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

private theorem hev_ofReal (P : Polynomial ℝ) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  simpa only [Complex.coe_algebraMap] using
    Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := P) (x := x)

private theorem eval_prod_X_sub_C_pow_ne_zero {S : Finset ℝ} {e : ℝ → ℕ} {w : ℝ}
    (hw : ∀ r ∈ S, w ≠ r) :
    (∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ e r).eval w ≠ 0 := by
  simp only [Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_ne_zero_iff]
  exact fun r hr => pow_ne_zero _ (sub_ne_zero.mpr (hw r hr))

private theorem inv_pow_tendsto_zero {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun r : ℝ => ((r : ℂ) ^ d)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hd))

private theorem poly_eval_div_pow_tendsto (P : Polynomial ℂ) (u : ℂ) {d : ℕ}
    (hd : P.natDegree ≤ d) :
    Tendsto (fun r : ℝ => P.eval ((r : ℂ) * u) / (r : ℂ) ^ d) atTop (𝓝 (P.coeff d * u ^ d)) := by
  have hlim : Tendsto (fun r : ℝ => ∑ i ∈ range (d + 1), P.coeff i * u ^ i * ((r : ℂ) ^ (d - i))⁻¹)
      atTop (𝓝 (∑ i ∈ range (d + 1), if i = d then P.coeff d * u ^ d else 0)) :=
    tendsto_finsetSum _ fun i hi => by
      rcases eq_or_ne i d with rfl | hid
      · simp
      · simpa [hid] using tendsto_const_nhds.mul
          (inv_pow_tendsto_zero (by have := mem_range.mp hi; omega))
  refine (by simpa using hlim : Tendsto _ _ _).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => ?_)
  simp only [P.eval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_pow, show (r : ℂ) ^ d = (r : ℂ) ^ i * (r : ℂ) ^ (d - i) by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))]]
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

private theorem poly_div_tendsto_zero {R₀ A : Polynomial ℂ} (hA : A.Monic)
    (hdeg : R₀.degree < A.degree) {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ => R₀.eval ((r : ℂ) * u) / A.eval ((r : ℂ) * u)) atTop (𝓝 0) := by
  have hR := poly_eval_div_pow_tendsto R₀ u (Polynomial.natDegree_le_natDegree hdeg.le)
  rw [Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.degree_eq_natDegree hA.ne_zero ▸ hdeg),
    zero_mul] at hR
  have hA_lim := poly_eval_div_pow_tendsto A u le_rfl
  rw [hA.coeff_natDegree, one_mul] at hA_lim
  refine (zero_div (u ^ A.natDegree) ▸ hR.div hA_lim (pow_ne_zero A.natDegree hu)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun r hr =>
      div_div_div_cancel_right₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne')) _ _)

private theorem exists_im_pos_pow_im_pos {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0) :
    ∃ u : ℂ, 0 < u.im ∧ 0 < ((c : ℂ) * u ^ n).im ∧ 0 < ((-c : ℂ) * u⁻¹ ^ n).im := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨θ, hθ0, hθpi, hsin⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧ 0 < c * Real.sin (n * θ) :=
    (lt_or_gt_of_ne hc).elim
      (fun hc => ⟨(Real.pi / 2 + Real.pi) / n, by positivity,
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]),
        by simpa [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0), Real.sin_add_pi] using
          neg_pos.mpr hc⟩)
      (fun hc => ⟨(Real.pi / 2) / n, by positivity,
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos]),
        by simpa [mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] using hc⟩)
  have hpow : Complex.exp ((θ : ℂ) * Complex.I) ^ n =
      Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul, ← mul_assoc, Complex.ofReal_mul, Complex.ofReal_natCast]
  refine ⟨Complex.exp ((θ : ℂ) * Complex.I),
    Complex.exp_ofReal_mul_I_im θ ▸ Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi,
    by rwa [hpow, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im], ?_⟩
  rw [inv_pow, hpow, ← Complex.exp_neg, ← neg_mul, neg_mul, Complex.neg_im,
    Complex.im_ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  linarith

private theorem herglotz_ray_limit {Q R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hR0 : R₀.degree < A.degree) {u : ℂ} (hu : u ≠ 0) :
    Tendsto (fun r : ℝ =>
      ((Q.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u) +
        (R₀.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u) /
          (A.map (algebraMap ℝ ℂ)).eval ((r : ℂ) * u)) / (r : ℂ) ^ Q.natDegree)
      atTop (𝓝 ((Q.leadingCoeff : ℂ) * u ^ Q.natDegree)) := by
  have hinv : Tendsto (fun r : ℝ => ((r : ℂ) ^ Q.natDegree)⁻¹) atTop
      (𝓝 (if Q.natDegree = 0 then (1 : ℂ) else 0)) := by
    split_ifs with hd
    · simp [hd]
    · exact inv_pow_tendsto_zero hd
  have hlim := (poly_eval_div_pow_tendsto (Q.map (algebraMap ℝ ℂ)) u
      Polynomial.natDegree_map_le).add
    ((poly_div_tendsto_zero (R₀ := R₀.map (algebraMap ℝ ℂ)) (hA.map (algebraMap ℝ ℂ))
      (by rwa [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
        Polynomial.degree_map_eq_of_injective Complex.ofReal_injective]) hu).mul hinv)
  rw [Polynomial.coeff_map, Complex.coe_algebraMap, Polynomial.coeff_natDegree, zero_mul,
    add_zero] at hlim
  exact hlim.congr fun r => by ring

private theorem herglotz_quot_deg_zero {Q R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hR0 : R₀.degree < A.degree)
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 ≤ Q.eval x + R₀.eval x / A.eval x)
    (him : ∀ z : ℂ, 0 < z.im →
      ((Q.map (algebraMap ℝ ℂ)).eval z +
        (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    Q.natDegree = 0 ∧ 0 ≤ Q.coeff 0 := by
  have hre := Complex.continuous_re.continuousAt.tendsto.comp
    (herglotz_ray_limit (Q := Q) hA hR0 one_ne_zero)
  rw [one_pow, mul_one, Complex.ofReal_re] at hre
  have hlc_nn : 0 ≤ Q.leadingCoeff := ge_of_tendsto hre
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr => by
      simpa only [Function.comp_apply, mul_one, hev_ofReal, ← Complex.ofReal_pow,
        ← Complex.ofReal_div, ← Complex.ofReal_add, Complex.ofReal_re] using
        div_nonneg (hpos r (by linarith)) (by positivity))
  have hQ0 : Q.natDegree = 0 := by
    by_contra hd0
    have hc_ne : Q.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr fun h0 => by simp [h0] at hd0
    obtain ⟨u, hu_im, hpow_im⟩ :
        ∃ u : ℂ, 0 < u.im ∧ 0 < ((Q.leadingCoeff : ℂ) * u ^ Q.natDegree).im := by
      by_cases h1 : Q.natDegree = 1
      · exact ⟨Complex.I, by simp, by simpa [h1] using lt_of_le_of_ne hlc_nn hc_ne.symm⟩
      · exact (exists_im_pos_pow_im_pos (n := Q.natDegree) (by omega) hc_ne).imp
          fun _ h => ⟨h.1, h.2.1⟩
    linarith [le_of_tendsto
      (Complex.continuous_im.continuousAt.tendsto.comp
        (herglotz_ray_limit (Q := Q) (u := u) hA hR0 (fun h => hu_im.ne' (h ▸ Complex.zero_im))))
      ((eventually_gt_atTop (0 : ℝ)).mono fun r hr => by
        simp only [Function.comp_apply, ← Complex.ofReal_pow, Complex.div_ofReal_im]
        exact div_nonpos_of_nonpos_of_nonneg
          (him _ (by simpa using mul_pos hr hu_im)) (pow_pos hr _).le)]
  exact ⟨hQ0, by rwa [Polynomial.leadingCoeff, hQ0] at hlc_nn⟩

private theorem eq_prod_roots_pow_count {A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) :
    A = ∏ r ∈ A.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ A.roots.count r :=
  (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hA hsplit).symm.trans
    (by simpa using Finset.prod_multiset_map_count A.roots fun r => Polynomial.X - Polynomial.C r)

private theorem map_eval_ne_zero_of_split {A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) {z : ℂ} (hz : 0 < z.im) :
    (A.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hA hsplit,
    Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  intro h0
  obtain ⟨r, -, hfz⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
  linarith [show z.im = 0 by simpa using congrArg Complex.im hfz]

private theorem herglotz_pole_im_nonpos {c₀ : ℝ} {R₀ A R₁ B : Polynomial ℝ} {r₀ : ℝ} {j m : ℕ}
    (hR0 : R₀ = (Polynomial.X - Polynomial.C r₀) ^ j * R₁)
    (hA : A = (Polynomial.X - Polynomial.C r₀) ^ m * B) (hjm : j < m)
    (hB0 : B.eval r₀ ≠ 0)
    (him : ∀ z : ℂ, 0 < z.im →
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0)
    {u : ℂ} (hu_im : 0 < u.im) :
    (((R₁.eval r₀ / B.eval r₀ : ℝ) : ℂ) * u⁻¹ ^ (m - j)).im ≤ 0 := by
  let R₁C := R₁.map (algebraMap ℝ ℂ)
  let BC := B.map (algebraMap ℝ ℂ)
  have hu : u ≠ 0 := fun h => hu_im.ne' (h ▸ Complex.zero_im)
  have hz : ContinuousAt (fun ε : ℝ => (r₀ : ℂ) + (ε : ℂ) * u) 0 :=
    continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have hcont : ContinuousAt (fun ε : ℝ => (ε : ℂ) ^ (m - j) * (c₀ : ℂ) +
      (R₁C.eval ((r₀ : ℂ) + (ε : ℂ) * u) / BC.eval ((r₀ : ℂ) + (ε : ℂ) * u)) * u⁻¹ ^ (m - j)) 0 :=
    ((Complex.continuous_ofReal.continuousAt.pow _).mul continuousAt_const).add
      (((R₁C.continuous.continuousAt.comp hz).div (BC.continuous.continuousAt.comp hz) (by
        simpa only [Function.comp_apply, BC, Complex.ofReal_zero, zero_mul, add_zero,
          hev_ofReal] using Complex.ofReal_ne_zero.mpr hB0)).mul continuousAt_const)
  have hcont' := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [R₁C, BC, Complex.ofReal_zero, zero_pow (by omega : m - j ≠ 0), zero_mul, add_zero,
    zero_add, hev_ofReal, ← Complex.ofReal_div] at hcont'
  exact le_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp
    (hcont'.congr' (f₂ := fun ε : ℝ => (ε : ℂ) ^ (m - j) * ((c₀ : ℂ) +
        (R₀.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u) /
        (A.map (algebraMap ℝ ℂ)).eval ((r₀ : ℂ) + (ε : ℂ) * u)))
      (eventually_nhdsWithin_of_forall fun ε hε => by
        have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hε).ne'
        simp only [hR0, hA, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap,
          add_sub_cancel_left]
        rw [show ((ε : ℂ) * u) ^ m = ((ε : ℂ) * u) ^ j * ((ε : ℂ) ^ (m - j) * u ^ (m - j)) by
          rw [← mul_pow, ← pow_add, Nat.add_sub_cancel' hjm.le],
          mul_assoc (((ε : ℂ) * u) ^ j), mul_div_mul_left _ _ (pow_ne_zero j (mul_ne_zero hε0 hu)),
          mul_add, ← mul_div_assoc, mul_assoc ((ε : ℂ) ^ (m - j)),
          mul_div_mul_left _ _ (pow_ne_zero (m - j) hε0), mul_comm (u ^ (m - j)), ← div_div,
          inv_pow, ← div_eq_mul_inv])))
    (eventually_nhdsWithin_of_forall fun ε hε => by
      simpa only [Function.comp_apply, ← Complex.ofReal_pow, Complex.im_ofReal_mul] using
        mul_nonpos_of_nonneg_of_nonpos (pow_pos (Set.mem_Ioi.mp hε) _).le
          (him ((r₀ : ℂ) + (ε : ℂ) * u) (by simpa using mul_pos (Set.mem_Ioi.mp hε) hu_im)))

private theorem herglotz_pole_order_le_one {c₀ : ℝ} {R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (hR0 : R₀ ≠ 0)
    (him : ∀ z : ℂ, 0 < z.im →
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0)
    {r₀ : ℝ} (hr₀ : r₀ ∈ A.roots) :
    A.roots.count r₀ - 1 ≤ R₀.rootMultiplicity r₀ := by
  let B₀ := ∏ r' ∈ A.roots.toFinset.erase r₀, (Polynomial.X - Polynomial.C r') ^ A.roots.count r'
  have hAB₀ : A = (Polynomial.X - Polynomial.C r₀) ^ A.roots.count r₀ * B₀ :=
    (eq_prod_roots_pow_count hA hsplit).trans
      (Finset.mul_prod_erase _ _ (Multiset.mem_toFinset.mpr hr₀)).symm
  have hB₀0 : B₀.eval r₀ ≠ 0 :=
    eval_prod_X_sub_C_pow_ne_zero fun _ hr' => (Finset.ne_of_mem_erase hr').symm
  obtain ⟨R₁₀, hR₁₀_eq, hR₁₀_nd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd R₀ hR0 r₀
  by_contra hlt
  have hα : R₁₀.eval r₀ / B₀.eval r₀ ≠ 0 := div_ne_zero
    (fun h => hR₁₀_nd (Polynomial.dvd_iff_isRoot.mpr h)) hB₀0
  obtain ⟨u, hu_im, _, hpow_im⟩ := exists_im_pos_pow_im_pos
    (by omega : 2 ≤ A.roots.count r₀ - R₀.rootMultiplicity r₀) (neg_ne_zero.mpr hα)
  rw [Complex.ofReal_neg, neg_neg] at hpow_im
  linarith [herglotz_pole_im_nonpos hR₁₀_eq hAB₀ (by omega) hB₀0 him hu_im]

private theorem eval_div_of_herglotz {c₀ : ℝ} {R₀ A : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree) (hdeg : R₀.degree < A.degree)
    {B_lo : ℝ} (hroots : ∀ r ∈ A.roots, r ≤ -B_lo)
    (him₀ : ∀ z : ℂ, 0 < z.im →
      ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    ∃ S_pos : Finset ℝ, ∃ res : ℝ → ℝ,
      (∀ r ∈ S_pos, 0 < res r ∧ r ≤ -B_lo) ∧
      ∀ w : ℝ, (∀ r ∈ A.roots, w ≠ r) →
        R₀.eval w / A.eval w = ∑ r ∈ S_pos, res r / (w - r) := by
  by_cases hR0 : R₀ = 0
  · exact ⟨∅, 0, by simp, fun w _ => by simp [hR0]⟩
  let S := A.roots.toFinset
  let A₁ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r)
  let D₀ := ∏ r ∈ S, (Polynomial.X - Polynomial.C r) ^ (A.roots.count r - 1)
  have hAeq : A = A₁ * D₀ := (eq_prod_roots_pow_count hA hsplit).trans <|
    (Finset.prod_congr rfl fun r hr => by
      rw [← pow_succ',
        Nat.sub_add_cancel (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr))]).trans
      Finset.prod_mul_distrib
  obtain ⟨R₂, hR0eq⟩ : D₀ ∣ R₀ := Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hne =>
      (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow)
    fun r hr => (pow_dvd_pow _ (herglotz_pole_order_le_one hA hsplit hR0 him₀
      (Multiset.mem_toFinset.mp hr))).trans (Polynomial.pow_rootMultiplicity_dvd R₀ r)
  have hdeg_lt : R₂.degree < S.card := by
    rw [hR0eq, hAeq, Polynomial.degree_mul, Polynomial.degree_mul, add_comm A₁.degree,
      show A₁.degree = S.card by
        simp [A₁, Polynomial.degree_prod, Polynomial.degree_X_sub_C]] at hdeg
    exact (WithBot.add_lt_add_iff_left (Polynomial.degree_ne_bot.mpr
      (Polynomial.monic_prod_of_monic _ _
        fun r _ => (Polynomial.monic_X_sub_C r).pow _).ne_zero)).mp
      hdeg
  have him₂ (z : ℂ) (hz : 0 < z.im) :
      ((c₀ : ℂ) + (R₂.map (algebraMap ℝ ℂ)).eval z / (A₁.map (algebraMap ℝ ℂ)).eval z).im ≤ 0 := by
    have hD0 : (D₀.map (algebraMap ℝ ℂ)).eval z ≠ 0 := fun h0 =>
      map_eval_ne_zero_of_split hA hsplit hz (by simp [hAeq, h0])
    simpa only [hR0eq, hAeq, Polynomial.map_mul, Polynomial.eval_mul,
      mul_comm ((D₀.map (algebraMap ℝ ℂ)).eval z), mul_div_mul_right _ _ hD0] using him₀ z hz
  let res : ℝ → ℝ := fun r => R₂.eval r / ∏ r' ∈ S.erase r, (r - r')
  have hres_nn (r : ℝ) (hr : r ∈ S) : 0 ≤ res r := by
    have hle := herglotz_pole_im_nonpos (R₁ := R₂)
      (B := ∏ r' ∈ S.erase r, (Polynomial.X - Polynomial.C r')) (j := 0) (m := 1) (by simp)
      (by
        simpa [A₁] using
          (Finset.mul_prod_erase S (fun r' => Polynomial.X - Polynomial.C r') hr).symm)
      zero_lt_one
      (by simpa using (eval_prod_X_sub_C_pow_ne_zero (e := fun _ => 1)
        fun _ hr' => (Finset.ne_of_mem_erase hr').symm))
      him₂ (by simp : 0 < Complex.I.im)
    simpa only [res, tsub_zero, pow_one, inv_I, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Complex.im_ofReal_mul, Complex.neg_im, Complex.I_im,
      mul_neg, mul_one, neg_nonpos] using hle
  refine ⟨S.filter (fun r => 0 < res r), res, fun r hr =>
    ⟨(Finset.mem_filter.mp hr).2, hroots r (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)⟩,
    fun w hw => ?_⟩
  have hne_w (r : ℝ) (hr : r ∈ S) : w ≠ r := hw r (Multiset.mem_toFinset.mp hr)
  rw [hR0eq, hAeq, Polynomial.eval_mul, Polynomial.eval_mul, mul_comm (D₀.eval w),
    mul_div_mul_right _ _ (eval_prod_X_sub_C_pow_ne_zero hne_w),
    Lagrange.eq_interpolate (v := id) (s := S) Function.injective_id.injOn hdeg_lt,
    Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Finset.sum_div,
    Finset.sum_filter_of_ne fun r hr hne =>
      (hres_nn r hr).lt_of_ne' fun h0 => hne (by rw [h0, zero_div])]
  refine sum_congr rfl fun r hr => ?_
  have hfac : A₁.eval w = (w - r) * ∏ r' ∈ S.erase r, (w - r') := by
    simpa [A₁, Polynomial.eval_prod] using (Finset.mul_prod_erase S (fun x => w - x) hr).symm
  simp only [Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, id_eq, hfac, res]
  field_simp [sub_ne_zero.mpr (hne_w r hr), Finset.prod_ne_zero_iff.mpr fun r' hr' =>
    sub_ne_zero.mpr (hne_w r' (Finset.mem_of_mem_erase hr'))]

private theorem rational_herglotz_quot_const {A R : Polynomial ℝ} (hA : A.Monic)
    (hsplit : A.roots.card = A.natDegree)
    (hroots : ∀ r ∈ A.roots, r < 0)
    (hpos_ge0 : ∀ x : ℝ, 0 ≤ x → 0 ≤ R.eval x / A.eval x)
    (him_uh : ∀ z : ℂ, 0 < z.im →
      ((R.map (algebraMap ℝ ℂ)).eval z / (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) :
    let R₀ := R %ₘ A; let c₀ := (R /ₘ A).coeff 0
    0 ≤ c₀ ∧ R₀.degree < A.degree ∧
      (∀ x : ℝ, (∀ r ∈ A.roots, r < x) → R.eval x / A.eval x = c₀ + R₀.eval x / A.eval x) ∧
      (∀ z : ℂ, 0 < z.im →
        ((c₀ : ℂ) + (R₀.map (algebraMap ℝ ℂ)).eval z /
          (A.map (algebraMap ℝ ℂ)).eval z).im ≤ 0) := by
  let Q := R /ₘ A
  let R₀ := R %ₘ A
  have hR0_deg : R₀.degree < A.degree := Polynomial.degree_modByMonic_lt R hA
  have heq {K : Type} [Field K] (f : ℝ →+* K) (z : K) (hz : (A.map f).eval z ≠ 0) :
      (R.map f).eval z / (A.map f).eval z =
        (Q.map f).eval z + (R₀.map f).eval z / (A.map f).eval z := by
    rw [← Polynomial.modByMonic_add_div R A, add_comm R₀, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.eval_add, Polynomial.eval_mul, add_div, mul_div_cancel_left₀ _ hz]
  have heq_real (x : ℝ) (hx : ∀ r ∈ A.roots, r < x) :
      R.eval x / A.eval x = Q.eval x + R₀.eval x / A.eval x := by
    have hAne : (A.map (RingHom.id ℝ)).eval x ≠ 0 := by
      rw [Polynomial.map_id, eq_prod_roots_pow_count hA hsplit]
      exact eval_prod_X_sub_C_pow_ne_zero fun r hr => (hx r (Multiset.mem_toFinset.mp hr)).ne'
    simpa only [Polynomial.map_id] using heq (RingHom.id ℝ) x hAne
  obtain ⟨hQ0, hc₀⟩ := herglotz_quot_deg_zero hA hR0_deg
    (fun x hx => (heq_real x fun r hr => by linarith [hroots r hr]) ▸ hpos_ge0 x hx)
    (fun z hz => heq (algebraMap ℝ ℂ) z (map_eval_ne_zero_of_split hA hsplit hz) ▸ him_uh z hz)
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
  exact ⟨hc₀, hR0_deg, fun x hx => by rw [heq_real x hx, hQ_eq, Polynomial.eval_C], fun z hz => by
    have h := him_uh z hz
    rwa [heq (algebraMap ℝ ℂ) z (map_eval_ne_zero_of_split hA hsplit hz), hQ_eq, Polynomial.map_C,
      Polynomial.eval_C, Complex.coe_algebraMap] at h⟩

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
  obtain ⟨hc₀, hR0_deg, heq_real, him₀⟩ := rational_herglotz_quot_const hA hsplit
    (fun r hr => by linarith [hroots r hr]) hpos_ge0 him_uh
  obtain ⟨S_pos, res, hres, hR0_sum⟩ := eval_div_of_herglotz hA hsplit hR0_deg hroots him₀
  let e := S_pos.equivFin.symm
  refine ⟨(R /ₘ A).coeff 0, S_pos.card, fun l => res (e l), fun l => -(e l : ℝ), hc₀,
    fun l => ⟨(hres _ (e l).property).1, by linarith [(hres _ (e l).property).2]⟩, fun w hw => ?_⟩
  have hsum_eq (x : ℝ) (hx : -B_lo < x) :
      R.eval x / A.eval x =
        (R /ₘ A).coeff 0 + ∑ l : Fin S_pos.card, res (e l) / (x + -(e l : ℝ)) := by
    rw [heq_real x (fun r hr => by linarith [hroots r hr]),
      hR0_sum x fun r hr _ => by linarith [hroots r hr],
      ← Finset.sum_coe_sort S_pos, ← Equiv.sum_comp e]
    simp only [sub_eq_add_neg]
  refine ⟨hsum_eq w (by linarith), ?_⟩
  rw [← Finset.sum_neg_distrib]
  simpa only [zero_add] using ((hasDerivAt_const w _).add
    (HasDerivAt.fun_sum fun l _ => by
      simpa only [zero_mul, zero_sub, mul_one, neg_div] using
        (hasDerivAt_const w (res (e l))).fun_div ((hasDerivAt_id' w).add_const (-(e l : ℝ)))
          (by linarith [(hres _ (e l).property).2]))).congr_of_eventuallyEq
    (Filter.Eventually.mono (Ioi_mem_nhds (by linarith : -B_lo < w)) fun _ hx =>
      hsum_eq _ (Set.mem_Ioi.mp hx))

end HerglotzPartialFraction

end Cslib.RealStable
