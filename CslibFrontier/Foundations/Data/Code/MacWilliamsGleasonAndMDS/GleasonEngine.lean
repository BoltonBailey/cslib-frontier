/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.SelfDual
public import Mathlib.Algebra.Field.Rat
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Gleason Existence and Rational Algebraic Independence Engine

This module provides the shared algebraic engine underlying Gleason's invariant-ring theorems for
Type I, Type II, and Type III self-dual codes without importing `Real`:

1. **Unified existence (`gleason_exists_unified`):** Given a MacWilliams eigenpolynomial `ψ_poly`
   of degree `≤ d₀` supported on `s ℕ` (`s ≥ 1`) with `ψ_poly(0) = 1` and step factor
   `X^s (1 - X^s)^s` of degree `s + s^2 ≤ d₀ * r_step` (satisfying the exact-degree or binary gap
   condition), every MacWilliams eigenpolynomial `p` of degree `≤ d₀ * m` supported on `s ℕ` has
   homogenization in `ℤ[homog d₀ ψ_poly, homog (d₀ * r_step) (X^s (1 - X^s)^s)]` (and equals
   `p(0) · ψ_poly^m` when `m < r_step`).
2. **Rational algebraic independence and uniqueness (`gleason_aeval_rat_injective`,
   `gleason_existsUnique_from_exists`):** Shows injectivity of `ℚ[U, V] → ℚ[X, Y]` sending
   `(U, V) ↦ (ψ, φ)` by evaluating at `(X, Y) = (T, S · T)` in `ℚ[S][T]` and inspecting the
   minimum `φ`-degree term in a homogeneous slice, lifting integer existence to uniqueness over
   both `ℤ` and `ℚ`.

## Main results

* `Cslib.Code.MacWilliamsGleason.gleason_exists_unified`: strong-induction existence theorem for
  homogeneous MacWilliams eigenpolynomials supported on `s ℕ`.
* `Cslib.Code.MacWilliamsGleason.gleason_aeval_rat_injective`: algebraic independence of a pair
  of weighted homogeneous generators over `ℚ`.
* `Cslib.Code.MacWilliamsGleason.gleason_existsUnique_from_exists`: upgrades integer existence and
  rational injectivity to unique polynomial representations over both `ℤ` and `ℚ`.

## Implementation notes

At each induction step of `gleason_exists_unified`, subtracting `p(0) · ψ^m` cancels the constant
term, `gleason_factor_phi` factors out `X^s (1 - X^s)^s`, `gleason_quotient_deg_bound` drops the
degree by `d₀ * r_step`, and `macwPoly_quot_of_mul` cancels the eigenpolynomial factor to obtain
the MacWilliams equation for the quotient.

## References

* A. M. Gleason, *Weight polynomials of self-dual codes and the MacWilliams identities*, Actes
  Congr. Intern. Math. Nice (1970/1971).
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

/-! ### Polynomial divisibility and `X^s`-composition helpers -/

private theorem dvd_of_pow_dvd_comp_pow {s : ℕ} (hs : 1 ≤ s) (h : Polynomial ℤ) :
    ∀ r : ℕ,
      (Polynomial.X - 1 : Polynomial ℚ) ^ r ∣
        (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) →
      (Polynomial.X - 1 : Polynomial ℤ) ^ r ∣ h
  | 0, _ => by simp only [pow_zero, one_dvd]
  | r + 1, hdvd => by
      rcases dvd_of_pow_dvd_comp_pow hs h r
        (dvd_trans (pow_dvd_pow _ (Nat.le_succ r)) hdvd) with ⟨h₀, rfl⟩
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.one_comp] at hdvd
      rw [← mul_geom_sum (Polynomial.X : Polynomial ℚ) s, mul_pow, mul_assoc, pow_succ] at hdvd
      have hdvd1 := (mul_dvd_mul_iff_left
        (pow_ne_zero r (by simpa using Polynomial.X_sub_C_ne_zero (1 : ℚ)))).mp hdvd
      rcases hdvd1 with ⟨q, hq⟩
      have hroot := congrArg (Polynomial.eval 1) hq
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_finsetSum,
        Polynomial.eval_X, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
        Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one, sub_self, zero_mul,
        mul_eq_zero] at hroot
      have heval : h₀.eval 1 = 0 := by
        simpa [Polynomial.eval_map_apply] using hroot.resolve_left (by positivity)
      rw [pow_succ]
      exact mul_dvd_mul_left _ (by simpa using Polynomial.dvd_iff_isRoot.mpr heval)

/-- Any polynomial supported on multiples of `s ≥ 1` factors as `h(X^s)` with `h(0) = g(0)`. -/
private theorem exists_comp_X_pow_of_coeff_supp_dvd {s : ℕ} (hs : 1 ≤ s) {g : Polynomial ℤ}
    (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w) :
    ∃ h : Polynomial ℤ, g = h.comp (Polynomial.X ^ s) ∧ h.coeff 0 = g.coeff 0 := by
  let h : Polynomial ℤ :=
    ∑ r ∈ range (g.natDegree / s + 1), Polynomial.C (g.coeff (s * r)) * Polynomial.X ^ r
  have hcoeff (m : ℕ) : h.coeff m = if m ≤ g.natDegree / s then g.coeff (s * m) else 0 := by
    simp only [h, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  have hg : g = h.comp (Polynomial.X ^ s) := by
    ext w
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand hs, hcoeff]
    split_ifs with hsw hle
    · rw [Nat.mul_div_cancel' hsw]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (Nat.lt_of_not_ge fun hle' => hle (Nat.div_le_div_right hle'))
    · exact by_contra fun hne => hsw (hg_supp w hne)
  exact ⟨h, hg, by
    simpa [← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand hs] using
      (congrArg (fun p => p.coeff 0) hg).symm⟩

private theorem coeff_pow_supp_dvd {s : ℕ} {ψ : Polynomial ℤ}
    (hψ_supp : ∀ w, ψ.coeff w ≠ 0 → s ∣ w) : ∀ k w, (ψ ^ k).coeff w ≠ 0 → s ∣ w
  | 0, w, hw => by
    rw [pow_zero, Polynomial.coeff_one] at hw
    split_ifs at hw with hw0
    · exact hw0 ▸ dvd_zero s
    · exact absurd rfl hw
  | k + 1, w, hw => by
    rw [pow_succ, Polynomial.coeff_mul] at hw
    rcases exists_ne_zero_of_sum_ne_zero hw with ⟨x, hx_mem, hx_ne⟩
    exact (mem_antidiagonal.mp hx_mem) ▸
      dvd_add (coeff_pow_supp_dvd hψ_supp k x.1 (left_ne_zero_of_mul hx_ne))
        (hψ_supp x.2 (right_ne_zero_of_mul hx_ne))

/-! ### MacWilliams eigenpolynomial factoring and degree descent -/

private theorem macwPoly_pow_eq (q : ℤ) (d₀ eig : ℕ) {ψ : Polynomial ℤ}
    (hψ_deg : ∀ w > d₀, ψ.coeff w = 0)
    (hψ_macw : Polynomial.C (eig : ℤ) * ψ = macwPoly q d₀ ψ) :
    ∀ m, Polynomial.C ((eig ^ m : ℕ) : ℤ) * ψ ^ m = macwPoly q (d₀ * m) (ψ ^ m)
  | 0 => by simp [macwPoly]
  | k + 1 => by
    rw [Nat.mul_succ, pow_succ ψ k, macwPoly_mul q (coeff_pow_gt hψ_deg k) hψ_deg,
      ← macwPoly_pow_eq q d₀ eig hψ_deg hψ_macw k, ← hψ_macw, pow_succ, Nat.cast_mul, map_mul]
    ring

/-- Cancels a nonzero MacWilliams eigenpolynomial factor `φ` from `macwPoly (N₁ + N₂) (φ * f)`. -/
private theorem macwPoly_quot_of_mul {q c₁ c₂ : ℤ} {N₁ N₂ : ℕ} {φ f : Polynomial ℤ}
    (hc₁ : c₁ ≠ 0) (hφ0 : φ ≠ 0)
    (hφ_deg : ∀ w > N₁, φ.coeff w = 0) (hf_deg : ∀ w > N₂, f.coeff w = 0)
    (hφ_macw : Polynomial.C c₁ * φ = macwPoly q N₁ φ)
    (hprod_macw : Polynomial.C (c₁ * c₂) * (φ * f) = macwPoly q (N₁ + N₂) (φ * f)) :
    Polynomial.C c₂ * f = macwPoly q N₂ f := by
  rw [macwPoly_mul q hφ_deg hf_deg, ← hφ_macw, map_mul] at hprod_macw
  refine mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr hc₁) hφ0) ?_
  rw [show Polynomial.C c₁ * φ * (Polynomial.C c₂ * f) =
    Polynomial.C c₁ * Polynomial.C c₂ * (φ * f) by ring]
  exact hprod_macw

/-- Factoring `X^s * (1 - X^s)^s` out of a MacWilliams eigenpolynomial `g` with `g(0) = 0` and
support in `s ℕ`. -/
private theorem gleason_factor_phi {q : ℤ} {N s c : ℕ} (hs : 1 ≤ s) (hc : 1 ≤ c)
    {g : Polynomial ℤ}
    (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w) (hg_zero : g.coeff 0 = 0)
    (hg_macw : Polynomial.C (c : ℤ) * g = macwPoly q N g) :
    ∃ f₀ : Polynomial ℤ, g = (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) *
      f₀.comp (Polynomial.X ^ s) := by
  obtain ⟨h, hg_eq_comp, hh0⟩ := exists_comp_X_pow_of_coeff_supp_dvd hs hg_supp
  have hdvd_1mX : (1 - Polynomial.X : Polynomial ℤ) ^ s ∣ Polynomial.C (c : ℤ) * g := by
    rw [hg_macw]
    refine dvd_sum fun w _ => ?_
    by_cases hw0 : g.coeff w = 0
    · simp [hw0]
    · have hws : s ≤ w :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => hw0 (h0 ▸ hg_zero)) (hg_supp w hw0)
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hws) _
  have hdvd_rat : (Polynomial.X - 1 : Polynomial ℚ) ^ s ∣
      (h.map (Int.castRingHom ℚ)).comp (Polynomial.X ^ s) := by
    have hmap := map_dvd (Polynomial.mapRingHom (Int.castRingHom ℚ)) hdvd_1mX
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C,
      Int.coe_castRingHom, Int.cast_natCast, hg_eq_comp, Polynomial.map_comp] at hmap
    have hunit : IsUnit (Polynomial.C (c : ℚ)) :=
      (Ne.isUnit (by positivity : (c : ℚ) ≠ 0)).map Polynomial.C
    refine hunit.dvd_mul_left.mp (dvd_trans ⟨(-1) ^ s, ?_⟩ hmap)
    rw [← mul_pow]
    congr 1
    ring
  have hdvd_h : (1 - Polynomial.X : Polynomial ℤ) ^ s ∣ h :=
    dvd_trans ⟨(-1) ^ s, by
      rw [← mul_pow]
      congr 1
      ring⟩ (dvd_of_pow_dvd_comp_pow hs h s hdvd_rat)
  rcases hdvd_h with ⟨u, hu⟩
  have hu0 : u.coeff 0 = 0 := by
    have h0 := congrArg (fun p => p.coeff 0) hu
    simpa [Polynomial.mul_coeff_zero, Polynomial.coeff_zero_eq_eval_zero, hh0, hg_zero] using
      h0.symm
  rcases Polynomial.X_dvd_iff.mpr hu0 with ⟨f₀, rfl⟩
  refine ⟨f₀, ?_⟩
  rw [hg_eq_comp, hu]
  simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp]
  ring

private theorem gleason_phi_natDegree {s : ℕ} (hs : 1 ≤ s) :
    (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ) ≠ 0 ∧
      (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s : Polynomial ℤ).natDegree = s + s * s := by
  have h1 : (1 - Polynomial.X ^ s : Polynomial ℤ) = -(Polynomial.X ^ s - Polynomial.C 1) := by
    simp
  have hne : (1 - Polynomial.X ^ s : Polynomial ℤ) ≠ 0 := by
    rw [h1, neg_ne_zero]
    exact (Polynomial.monic_X_pow_sub_C 1 (by omega)).ne_zero
  refine ⟨mul_ne_zero (pow_ne_zero s Polynomial.X_ne_zero) (pow_ne_zero s hne), ?_⟩
  rw [Polynomial.natDegree_mul (pow_ne_zero s Polynomial.X_ne_zero) (pow_ne_zero s hne),
    Polynomial.natDegree_X_pow, Polynomial.natDegree_pow, h1, Polynomial.natDegree_neg,
    Polynomial.natDegree_X_pow_sub_C]

private theorem macwPoly_two_top_coeff_eq_eval_one {N s : ℕ} (heven_s : Even s)
    {g : Polynomial ℤ} (hg_deg : ∀ w > N, g.coeff w = 0)
    (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w) :
    (macwPoly 2 N g).coeff N = g.eval 1 := by
  rw [macwPoly, Polynomial.finsetSum_coeff, Polynomial.eval_eq_sum_range'
    (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_deg))]
  refine sum_congr rfl fun w hw => ?_
  have hw' : w ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hw)
  rw [mul_assoc, Polynomial.coeff_C_mul, one_pow, mul_one]
  by_cases hgw : g.coeff w = 0
  · simp [hgw]
  · have heven_w : Even w := even_iff_two_dvd.mpr
      (dvd_trans (even_iff_two_dvd.mp heven_s) (hg_supp w hgw))
    have h21 : (1 + Polynomial.C ((2 : ℤ) - 1) * Polynomial.X : Polynomial ℤ) =
        Polynomial.X + Polynomial.C 1 := by
      rw [show (2 : ℤ) - 1 = 1 by decide, map_one, one_mul, add_comm]
    have h1m : (1 - Polynomial.X : Polynomial ℤ) ^ w = (Polynomial.X - Polynomial.C 1) ^ w := by
      rw [← neg_sub Polynomial.X 1, heven_w.neg_pow, Polynomial.C_1]
    set P : Polynomial ℤ :=
      (Polynomial.X + Polynomial.C 1) ^ (N - w) * (Polynomial.X - Polynomial.C 1) ^ w
    have hmon : P.Monic :=
      ((Polynomial.monic_X_add_C 1).pow _).mul ((Polynomial.monic_X_sub_C 1).pow _)
    have hnd : P.natDegree = N := by
      rw [((Polynomial.monic_X_add_C 1).pow _).natDegree_mul ((Polynomial.monic_X_sub_C 1).pow _),
        Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, Polynomial.natDegree_pow,
        Polynomial.natDegree_X_sub_C, mul_one, mul_one, Nat.sub_add_cancel hw']
    have hlc := hmon.leadingCoeff
    rw [Polynomial.leadingCoeff, hnd] at hlc
    rw [h21, h1m, hlc, mul_one]

/-- Degree descent and MacWilliams invariance for the nonzero quotient `f` after factoring out
`X^s (1 - X^s)^s` in Gleason's theorem. -/
private theorem gleason_quotient_descent {q : ℤ} {d₀ r_step s eig m : ℕ} (hs : 1 ≤ s)
    (heig : 1 ≤ eig) (hφ_deg : s + s * s ≤ d₀ * r_step)
    (hφ_macw : Polynomial.C ((eig ^ r_step : ℕ) : ℤ) *
        (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) =
      macwPoly q (d₀ * r_step) (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s))
    {g f : Polynomial ℤ} (hf0 : f ≠ 0)
    (hg_fact : g = Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s * f)
    (hg_deg : ∀ w > d₀ * m, g.coeff w = 0) (hg_supp : ∀ w, g.coeff w ≠ 0 → s ∣ w)
    (hg_macw : Polynomial.C ((eig ^ m : ℕ) : ℤ) * g = macwPoly q (d₀ * m) g)
    (h_gap : d₀ * r_step = s + s * s ∨
      (q = 2 ∧ Even s ∧ s ∣ d₀ ∧ d₀ * r_step ≤ s + s * s + s)) :
    r_step ≤ m ∧ 1 ≤ r_step ∧ (∀ w > d₀ * (m - r_step), f.coeff w = 0) ∧
      Polynomial.C ((eig ^ (m - r_step) : ℕ) : ℤ) * f = macwPoly q (d₀ * (m - r_step)) f := by
  have hφ_props := gleason_phi_natDegree hs
  have hg_nd : g.natDegree = (s + s * s) + f.natDegree := by
    rw [hg_fact, Polynomial.natDegree_mul hφ_props.1 hf0, hφ_props.2]
  have hg_le_dm := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_deg
  have hbound : d₀ * r_step + f.natDegree ≤ d₀ * m := by
    rcases h_gap with hgap_eq | ⟨hq2, heven_s, hsdvd, hgap_le⟩
    · omega
    · have htop := congrArg (fun u => u.coeff (d₀ * m)) hg_macw
      have hg_eval1 : g.eval 1 = 0 := by simp [hg_fact, zero_pow (by omega : s ≠ 0)]
      rw [hq2, Polynomial.coeff_C_mul,
        macwPoly_two_top_coeff_eq_eval_one heven_s hg_deg hg_supp, hg_eval1] at htop
      have hg_top : g.coeff (d₀ * m) = 0 :=
        (mul_eq_zero.mp htop).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero m (by omega)))
      have hgn0 : g ≠ 0 := hg_fact ▸ mul_ne_zero hφ_props.1 hf0
      have hnd_lt : g.natDegree < d₀ * m := lt_of_le_of_ne hg_le_dm fun heq =>
        Polynomial.leadingCoeff_ne_zero.mpr hgn0 (by rwa [Polynomial.leadingCoeff, heq])
      rcases hg_supp g.natDegree (Polynomial.leadingCoeff_ne_zero.mpr hgn0) with ⟨r₁, hr₁⟩
      rcases dvd_mul_of_dvd_left hsdvd m with ⟨r₂, hr₂⟩
      have hmul : s * (r₁ + 1) ≤ s * r₂ :=
        Nat.mul_le_mul_left s (Nat.lt_of_mul_lt_mul_left (by omega : s * r₁ < s * r₂))
      rw [Nat.mul_add, mul_one] at hmul
      omega
  have hd₀ : 0 < d₀ := Nat.pos_of_mul_pos_right (by omega : 0 < d₀ * r_step)
  have hr_le_m : r_step ≤ m := Nat.le_of_mul_le_mul_left (by omega) hd₀
  have hf_deg : ∀ w > d₀ * (m - r_step), f.coeff w = 0 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mp (by
      rw [Nat.mul_sub_left_distrib]
      omega)
  have hdm : d₀ * m = d₀ * r_step + d₀ * (m - r_step) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hr_le_m]
  exact ⟨hr_le_m, Nat.pos_of_mul_pos_left (by omega : 0 < d₀ * r_step), hf_deg,
    macwPoly_quot_of_mul (Nat.cast_ne_zero.mpr (pow_ne_zero r_step (by omega))) hφ_props.1
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mp (hφ_props.2 ▸ hφ_deg)) hf_deg hφ_macw (by
        rwa [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hr_le_m, ← hdm, ← hg_fact])⟩

private theorem macwPoly_sub_C_mul (q : ℤ) (N : ℕ) (a : ℤ) (p r : Polynomial ℤ) :
    macwPoly q N (p - Polynomial.C a * r) =
      macwPoly q N p - Polynomial.C a * macwPoly q N r := by
  sum_ring [macwPoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul, map_sub, map_mul]

/-- Unified strong-induction existence theorem for Gleason's invariant rings (Type I, II, III). -/
theorem gleason_exists_unified (q : ℤ) (d₀ r_step s eig : ℕ)
    (hs : 1 ≤ s) (heig : 1 ≤ eig)
    (ψ_poly : Polynomial ℤ)
    (hψ_deg : ∀ w > d₀, ψ_poly.coeff w = 0)
    (hψ_supp : ∀ w, ψ_poly.coeff w ≠ 0 → s ∣ w)
    (hψ_zero : ψ_poly.coeff 0 = 1)
    (hψ_macw : Polynomial.C (eig : ℤ) * ψ_poly = macwPoly q d₀ ψ_poly)
    (hφ_deg : s + s * s ≤ d₀ * r_step)
    (hφ_macw : Polynomial.C ((eig ^ r_step : ℕ) : ℤ) *
        (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s) =
      macwPoly q (d₀ * r_step) (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s))
    (h_gap : d₀ * r_step = s + s * s ∨
      (q = 2 ∧ Even s ∧ s ∣ d₀ ∧ d₀ * r_step ≤ s + s * s + s)) :
    ∀ (m : ℕ) (p : Polynomial ℤ),
      (∀ w > d₀ * m, p.coeff w = 0) →
      (∀ w, p.coeff w ≠ 0 → s ∣ w) →
      Polynomial.C ((eig ^ m : ℕ) : ℤ) * p = macwPoly q (d₀ * m) p →
      (∃ P : MvPolynomial (Fin 2) ℤ,
        homog (d₀ * m) p =
          MvPolynomial.aeval
            ![homog d₀ ψ_poly,
              homog (d₀ * r_step) (Polynomial.X ^ s * (1 - Polynomial.X ^ s) ^ s)] P) ∧
      (m < r_step → p = Polynomial.C (p.coeff 0) * ψ_poly ^ m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro p hp_deg hp_supp hp_macw
    rcases eq_or_ne m 0 with rfl | hm_ne
    · refine ⟨⟨MvPolynomial.C (p.coeff 0), by simp [homog]⟩, fun _ => ?_⟩
      simpa using Polynomial.as_sum_range_C_mul_X_pow' p
        (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp_deg))
    · let g : Polynomial ℤ := p - Polynomial.C (p.coeff 0) * ψ_poly ^ m
      have hg_deg (w : ℕ) (hw : w > d₀ * m) : g.coeff w = 0 := by
        simp [g, hp_deg w hw, coeff_pow_gt hψ_deg m w hw]
      have hg_supp (w : ℕ) (hw : g.coeff w ≠ 0) : s ∣ w := by
        by_cases hw1 : p.coeff w = 0
        · simp only [g, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hw1, zero_sub,
            neg_ne_zero] at hw
          exact coeff_pow_supp_dvd hψ_supp m w (right_ne_zero_of_mul hw)
        · exact hp_supp w hw1
      have hg_zero : g.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp [g, ← Polynomial.coeff_zero_eq_eval_zero, hψ_zero]
      have hg_macw : Polynomial.C ((eig ^ m : ℕ) : ℤ) * g = macwPoly q (d₀ * m) g := by
        dsimp only [g]
        rw [macwPoly_sub_C_mul, ← hp_macw, ← macwPoly_pow_eq q d₀ eig hψ_deg hψ_macw m]
        ring
      obtain ⟨f₀, hg_fact⟩ :=
        gleason_factor_phi hs (Nat.one_le_pow m eig heig) hg_supp hg_zero hg_macw
      let f : Polynomial ℤ := f₀.comp (Polynomial.X ^ s)
      by_cases hf0 : f = 0
      · have hp_eq := sub_eq_zero.mp (hg_fact.trans (mul_eq_zero_of_right _ hf0))
        refine ⟨⟨MvPolynomial.C (p.coeff 0) * MvPolynomial.X 0 ^ m, ?_⟩, fun _ => hp_eq⟩
        conv_lhs => rw [hp_eq]
        rw [homog_C_mul, homog_pow hψ_deg m]
        simp
      · obtain ⟨hr_le_m, hr_pos, hf_deg, hf_macw⟩ := gleason_quotient_descent hs heig hφ_deg
          hφ_macw hf0 hg_fact hg_deg hg_supp hg_macw h_gap
        have hf_supp (w : ℕ) (hw : f.coeff w ≠ 0) : s ∣ w := by_contra fun hns =>
          hw (by simp [f, ← Polynomial.expand_eq_comp_X_pow, Polynomial.coeff_expand hs, hns])
        rcases (ih (m - r_step) (Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) hr_pos)
          f hf_deg hf_supp hf_macw).1 with ⟨P₀, hP₀⟩
        refine ⟨⟨MvPolynomial.C (p.coeff 0) * MvPolynomial.X 0 ^ m + MvPolynomial.X 1 * P₀, ?_⟩,
          fun hlt => absurd hlt (not_lt_of_ge hr_le_m)⟩
        conv_lhs => rw [eq_add_of_sub_eq' hg_fact]
        rw [homog_add, homog_C_mul, homog_pow hψ_deg m,
          show d₀ * m = d₀ * r_step + d₀ * (m - r_step) by
            rw [← Nat.mul_add, Nat.add_sub_of_le hr_le_m],
          homog_mul (Polynomial.natDegree_le_iff_coeff_eq_zero.mp
            ((gleason_phi_natDegree hs).2 ▸ hφ_deg)) hf_deg, hP₀]
        simp

/-! ### Rational algebraic independence and uniqueness -/

private theorem evST_aeval_expand {d_ψ d_φ s : ℕ} (ψ φ : MvPolynomial (Fin 2) ℤ)
    (ψ_T g_T : Polynomial ℚ) (Δ : MvPolynomial (Fin 2) ℚ)
    (hψ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) ψ) =
      Polynomial.C ψ_T * Polynomial.X ^ d_ψ)
    (hφ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) φ) =
      Polynomial.C (Polynomial.X ^ s * g_T) * Polynomial.X ^ d_φ) :
    MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ, MvPolynomial.map (Int.castRingHom ℚ) φ] Δ) =
      ∑ m ∈ Δ.support,
        Polynomial.C (Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 *
          (Polynomial.X ^ s * g_T) ^ m 1) * Polynomial.X ^ (d_ψ * m 0 + d_φ * m 1) := by
  classical
  conv_lhs =>
    rw [MvPolynomial.as_sum Δ]
    simp only [map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp [hψ_ev, hφ_ev, pow_add, pow_mul]
  ring

/-- Algebraic independence over `ℚ` of two homogeneous bivariate generators `(ψ, φ)` of degrees
`(d_ψ, d_φ)` whose dehomogenizations have constant term `1` and vanishing order `s ≥ 1`. -/
theorem gleason_aeval_rat_injective (d_ψ d_φ s : ℕ) (hd_ψ : 1 ≤ d_ψ) (hs : 1 ≤ s)
    (ψ φ : MvPolynomial (Fin 2) ℤ)
    (ψ_T g_T : Polynomial ℚ)
    (hψ_zero : ψ_T.coeff 0 = 1) (hg_zero : g_T.coeff 0 = 1)
    (hψ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) ψ) =
      Polynomial.C ψ_T * Polynomial.X ^ d_ψ)
    (hφ_ev : MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.map (Int.castRingHom ℚ) φ) =
      Polynomial.C (Polynomial.X ^ s * g_T) * Polynomial.X ^ d_φ) :
    Function.Injective
      (MvPolynomial.aeval (R := ℚ)
        ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
          MvPolynomial.map (Int.castRingHom ℚ) φ]) := by
  classical
  intro Q₁ Q₂ hQ
  by_contra hne
  let Δ : MvPolynomial (Fin 2) ℚ := Q₁ - Q₂
  rcases MvPolynomial.support_nonempty.mpr (sub_ne_zero.mpr hne) with ⟨m₀, hm₀⟩
  let D : ℕ := d_ψ * m₀ 0 + d_φ * m₀ 1
  let S_D := Δ.support.filter fun m => D = d_ψ * m 0 + d_φ * m 1
  rcases S_D.exists_min_image (fun m => m 1) ⟨m₀, mem_filter.mpr ⟨hm₀, rfl⟩⟩ with
    ⟨m_min, hm_min_SD, hm_min_le⟩
  have hcoeffD : (∑ m ∈ S_D,
      Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 * (Polynomial.X ^ s * g_T) ^ m 1) = 0 := by
    have h0 := congrArg (fun P => P.coeff D) (show MvPolynomial.aeval (R := ℚ)
        (![Polynomial.X, Polynomial.C Polynomial.X * Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℚ))
        (MvPolynomial.aeval ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
          MvPolynomial.map (Int.castRingHom ℚ) φ] Δ) = 0 by simp [Δ, hQ])
    simpa only [evST_aeval_expand ψ φ ψ_T g_T Δ hψ_ev hφ_ev, Polynomial.coeff_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, ← sum_filter] using h0
  have hterm_rew (m : Fin 2 →₀ ℕ) :
      Polynomial.C (Δ.coeff m) * ψ_T ^ m 0 * (Polynomial.X ^ s * g_T) ^ m 1 =
        Polynomial.X ^ (s * m 1) * (Polynomial.C (Δ.coeff m) * (ψ_T ^ m 0 * g_T ^ m 1)) := by
    rw [mul_pow, ← pow_mul]
    ring
  have hcoeff_sb := congrArg (fun p => p.coeff (s * m_min 1)) hcoeffD
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, sum_eq_single m_min] at hcoeff_sb
  · rw [hterm_rew, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero] at hcoeff_sb
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
      hψ_zero, hg_zero, one_pow, mul_one] at hcoeff_sb
    exact (MvPolynomial.mem_support_iff.mp (mem_filter.mp hm_min_SD).1) hcoeff_sb
  · intro m hm_SD hm_ne
    have hlt : m_min 1 < m 1 := lt_of_le_of_ne (hm_min_le m hm_SD) fun heq1 => hm_ne <| by
      have hD := (mem_filter.mp hm_min_SD).2.symm.trans (mem_filter.mp hm_SD).2
      rw [heq1] at hD
      exact Finsupp.ext (Fin.forall_fin_two.mpr
        ⟨(Nat.eq_of_mul_eq_mul_left hd_ψ (by omega)).symm, heq1.symm⟩)
    rw [hterm_rew, Polynomial.coeff_X_pow_mul',
      ite_eq_right (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hlt hs))]
  · exact absurd hm_min_SD

/-- Lifts integer polynomial existence plus rational injectivity to unique representations over both
`ℤ` and `ℚ`. -/
theorem gleason_existsUnique_from_exists
    {W ψ φ : MvPolynomial (Fin 2) ℤ}
    (hex : ∃ P : MvPolynomial (Fin 2) ℤ, W = MvPolynomial.aeval ![ψ, φ] P)
    (hinj : Function.Injective
      (MvPolynomial.aeval (R := ℚ)
        ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
          MvPolynomial.map (Int.castRingHom ℚ) φ])) :
    (∃! P : MvPolynomial (Fin 2) ℤ, W = MvPolynomial.aeval ![ψ, φ] P) ∧
    (∃! Q : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.map (Int.castRingHom ℚ) W =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
            MvPolynomial.map (Int.castRingHom ℚ) φ] Q) := by
  rcases hex with ⟨P, rfl⟩
  have hmap (R : MvPolynomial (Fin 2) ℤ) :
      MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.aeval ![ψ, φ] R) =
        MvPolynomial.aeval
          ![MvPolynomial.map (Int.castRingHom ℚ) ψ,
            MvPolynomial.map (Int.castRingHom ℚ) φ]
          (MvPolynomial.map (Int.castRingHom ℚ) R) := by
    rw [MvPolynomial.map_aeval_eq_aeval_map (Int.castRingHom ℚ)
      (MvPolynomial.map (Int.castRingHom ℚ)) (RingHom.ext fun _ => by simp)]
    congr 2
    exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  exact ⟨⟨P, rfl, fun P' hP' => MvPolynomial.map_injective _ Int.cast_injective
      (hinj (by rw [← hmap, ← hmap, ← hP']))⟩,
    ⟨MvPolynomial.map (Int.castRingHom ℚ) P, hmap P,
      fun Q' hQ' => hinj (by rw [← hQ', hmap])⟩⟩

end Cslib.Code.MacWilliamsGleason
