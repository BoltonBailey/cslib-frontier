/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib / Cslib, Cauchy rational-function and Cauchy reconstruction)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Data.Polynomial.RingLagrange
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rational-function and Cauchy reconstruction over fields and finite fields

Implements extended-Euclidean rational-function reconstruction
(`Cslib.ForMathlib.Polynomial.PolyRat.reconstruct`) over `F[X] / (M)` for an arbitrary field `F`
(including finite fields such as `ZMod p`), together with degree-based height and denominator
bounds, modular uniqueness, completeness under `N + D < M.natDegree`, and Cauchy rational-function
interpolation (`Cslib.ForMathlib.Polynomial.PolyRat.cauchy`) from evaluation points via
`Lagrange.interpolate`.

## Main definitions

* `Cslib.ForMathlib.Polynomial.PolyRat`: documented fraction pair `{ num, den : F[X] }`.
* `Cslib.ForMathlib.Polynomial.PolyRat.height`: degree height `max num.natDegree den.natDegree`.
* `Cslib.ForMathlib.Polynomial.PolyRat.reconstruct`: extended-Euclidean rational-function
  reconstruction modulo `M : F[X]` with numerator degree bound `N` and denominator degree bound `D`.
* `Cslib.ForMathlib.Polynomial.PolyRat.cauchy`: Cauchy rational-function interpolation from
  evaluations on a finset `s : Finset F`.

## Main results

* `Cslib.ForMathlib.Polynomial.PolyRat.mul_eq_mul_of_dvd_sub_of_degree_lt`,
  `Cslib.ForMathlib.Polynomial.PolyRat.eq_of_isCoprime_of_monic`,
  `Cslib.ForMathlib.Polynomial.PolyRat.eq_of_dvd_sub_of_bounds`,
  `Cslib.ForMathlib.Polynomial.PolyRat.eq_of_dvd_sub_of_height_lt`: modular uniqueness under
  degree and height bounds.
* `Cslib.ForMathlib.Polynomial.PolyRat.reconstruct_eq_some`: soundness (monicity,
  degree/denominator bounds, coprimality, and modular congruence).
* `Cslib.ForMathlib.Polynomial.PolyRat.reconstruct_of_eq`: recovery of a reduced pair in the given
  residue class and degree bounds when its denominator is monic and coprime to `M` and
  `N + D < M.natDegree`.
* `Cslib.ForMathlib.Polynomial.PolyRat.cauchy_eq_some`,
  `Cslib.ForMathlib.Polynomial.PolyRat.cauchy_of_eq`: soundness and recovery for Cauchy
  rational-function interpolation at evaluations on `s : Finset F`.

## References

* [J. von zur Gathen, J. Gerhard, *Modern Computer Algebra*][vonZurGathenGerhard2013], §§5.7–5.8
  (§5.7, p. 115 for rational function reconstruction; §5.8, p. 118 for Cauchy interpolation).
-/

public section

open Polynomial

namespace Cslib.ForMathlib.Polynomial

open Finset

/-- A rational-function numerator-denominator pair `num / den` over `F[X]`. -/
@[ext]
structure PolyRat (F : Type*) [Semiring F] where
  /-- Numerator polynomial. -/
  num : F[X]
  /-- Denominator polynomial. -/
  den : F[X]

namespace PolyRat

noncomputable section

section HeightAndUniqueness

variable {F : Type*}

/-- Polynomial degree height `max num.natDegree den.natDegree`. -/
@[expose] def height [Semiring F] (p : PolyRat F) : ℕ :=
  max p.num.natDegree p.den.natDegree

theorem height_def [Semiring F] (p : PolyRat F) :
    p.height = max p.num.natDegree p.den.natDegree :=
  rfl

theorem natDegree_num_le_height [Semiring F] (p : PolyRat F) : p.num.natDegree ≤ p.height :=
  le_max_left _ _

theorem natDegree_den_le_height [Semiring F] (p : PolyRat F) : p.den.natDegree ≤ p.height :=
  le_max_right _ _

private theorem dvd_cross_of_same_residue [CommRing F] {M u : F[X]} {p q : PolyRat F} :
    M ∣ p.num - p.den * u → M ∣ q.num - q.den * u → M ∣ p.num * q.den - q.num * p.den := by
  simpa only [mul_one, mul_neg, ← sub_eq_add_neg, mul_comm p.den q.num] using
    (dvd_mul_sub_mul_mul_left_of_dvd (p := M) (a := p.num) (b := p.den) (c := q.num)
      (d := q.den) (x := 1) (y := -u))

/-- Cross-multiplication uniqueness modulo `M`: if `M ∣ p.num - p.den * u`,
`M ∣ q.num - q.den * u`, `(p.num.degree + q.den.degree < M.degree)`, and
`(q.num.degree + p.den.degree < M.degree)`, then `p.num * q.den = q.num * p.den`. -/
theorem mul_eq_mul_of_dvd_sub_of_degree_lt [Field F] {M u : F[X]} {p q : PolyRat F}
    (hp : M ∣ p.num - p.den * u) (hq : M ∣ q.num - q.den * u)
    (hdeg₁ : p.num.degree + q.den.degree < M.degree)
    (hdeg₂ : q.num.degree + p.den.degree < M.degree) :
    p.num * q.den = q.num * p.den := by
  refine sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (dvd_cross_of_same_residue hp hq) ?_)
  apply (degree_sub_le ..).trans_lt
  simpa only [degree_mul] using max_lt hdeg₁ hdeg₂

/-- Two reduced monic pairs with the same cross-product are equal. -/
theorem eq_of_isCoprime_of_monic [Field F] {p q : PolyRat F} (hmul : p.num * q.den = q.num * p.den)
    (hcp : IsCoprime p.num p.den) (hcq : IsCoprime q.num q.den) (hmp : p.den.Monic)
    (hmq : q.den.Monic) : p = q := by
  have hden : p.den = q.den := Polynomial.eq_of_monic_of_associated hmp hmq <|
    associated_of_dvd_dvd (hcp.symm.dvd_of_dvd_mul_left ⟨q.num, by rw [hmul, mul_comm]⟩)
      (hcq.symm.dvd_of_dvd_mul_left ⟨p.num, by rw [← hmul, mul_comm]⟩)
  exact PolyRat.ext (mul_right_cancel₀ hmq.ne_zero (hden ▸ hmul)) hden

private theorem eq_of_dvd_sub_of_deg_bounds [Field F] {M u : F[X]} {Np Dp Nq Dq : ℕ}
    {p q : PolyRat F} (hMp : p.den.Monic) (hMq : q.den.Monic) (hcp : IsCoprime p.num p.den)
    (hcq : IsCoprime q.num q.den) (hpn : p.num.degree ≤ Np) (hqn : q.num.degree ≤ Nq)
    (hpd : p.den.natDegree ≤ Dp) (hqd : q.den.natDegree ≤ Dq)
    (h1 : Np + Dq < M.natDegree) (h2 : Nq + Dp < M.natDegree)
    (hp : M ∣ p.num - p.den * u) (hq : M ∣ q.num - q.den * u) : p = q := by
  have hM : M ≠ 0 := fun h0 => by simp [h0] at h1
  have hlt {a b : F[X]} {Na Db : ℕ} (ha : a.degree ≤ Na) (hb : b.natDegree ≤ Db)
      (h : Na + Db < M.natDegree) : a.degree + b.degree < M.degree :=
    (add_le_add ha (degree_le_natDegree.trans (Nat.cast_le.mpr hb))).trans_lt <| by
      rw [degree_eq_natDegree hM, ← Nat.cast_add]
      exact WithBot.coe_lt_coe.mpr h
  exact eq_of_isCoprime_of_monic
    (mul_eq_mul_of_dvd_sub_of_degree_lt hp hq (hlt hpn hqd h1) (hlt hqn hpd h2)) hcp hcq hMp hMq

/-- Modular uniqueness of reduced monic pairs under numerator/denominator degree bounds
`N + D < M.natDegree`. -/
theorem eq_of_dvd_sub_of_bounds [Field F] {M u : F[X]} {N D : ℕ} {p q : PolyRat F}
    (hMp : p.den.Monic) (hMq : q.den.Monic) (hcp : IsCoprime p.num p.den)
    (hcq : IsCoprime q.num q.den) (hpn : p.num.degree ≤ N) (hqn : q.num.degree ≤ N)
    (hpd : p.den.natDegree ≤ D) (hqd : q.den.natDegree ≤ D) (hMdeg : N + D < M.natDegree)
    (hp : M ∣ p.num - p.den * u) (hq : M ∣ q.num - q.den * u) : p = q :=
  eq_of_dvd_sub_of_deg_bounds hMp hMq hcp hcq hpn hqn hpd hqd hMdeg hMdeg hp hq

/-- Modular uniqueness of reduced monic pairs under `PolyRat.height`: if `M ∣ p.num - p.den * u`,
`M ∣ q.num - q.den * u`, and `p.height + q.height < M.natDegree`, then `p = q`. -/
theorem eq_of_dvd_sub_of_height_lt [Field F] {M u : F[X]} {p q : PolyRat F}
    (hMp : p.den.Monic) (hMq : q.den.Monic) (hcp : IsCoprime p.num p.den)
    (hcq : IsCoprime q.num q.den) (hMdeg : p.height + q.height < M.natDegree)
    (hp : M ∣ p.num - p.den * u) (hq : M ∣ q.num - q.den * u) : p = q :=
  eq_of_dvd_sub_of_deg_bounds hMp hMq hcp hcq
    (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr p.natDegree_num_le_height))
    (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr q.natDegree_num_le_height))
    p.natDegree_den_le_height q.natDegree_den_le_height hMdeg (add_comm p.height q.height ▸ hMdeg)
    hp hq

end HeightAndUniqueness

section EuclideanReconstruction

variable {F : Type*} [Field F]

private structure PolyEuclidState (F : Type*) [Field F] where
  r0 : F[X]
  t0 : F[X]
  r1 : F[X]
  t1 : F[X]

private lemma polyMeasure_mod_lt {r0 r1 : F[X]} (hr1 : r1 ≠ 0) :
    letI := Classical.decEq F
    (r0 % r1).natDegree + (if r0 % r1 = 0 then 0 else 1) <
      r1.natDegree + (if r1 = 0 then 0 else 1) := by
  classical
  rcases eq_or_ne (r0 % r1) 0 with h | h
  · simp [hr1, h]
  · simpa [hr1, h] using Polynomial.natDegree_lt_natDegree h (Polynomial.degree_mod_lt r0 hr1)

open Classical in
private def polyLoop (N : ℕ) (r0 t0 r1 t1 : F[X]) : PolyEuclidState F :=
  if _h : (N : WithBot ℕ) < r1.degree then
    let q := r0 / r1
    let r2 := r0 % r1
    let t2 := t0 - q * t1
    polyLoop N r1 t1 r2 t2
  else
    ⟨r0, t0, r1, t1⟩
termination_by r1.natDegree + (if r1 = 0 then 0 else 1)
decreasing_by
  have hr1 : r1 ≠ 0 := fun h0 => by simp [h0] at _h
  have hlt := polyMeasure_mod_lt (r0 := r0) hr1
  simpa only [EuclideanDomain.mod_eq_zero] using hlt

private structure PolyStepInv (M u r0 t0 r1 t1 : F[X]) : Prop where
  r1_lt : r1.degree < r0.degree
  mod0 : M ∣ r0 - t0 * u
  mod1 : M ∣ r1 - t1 * u
  t_deg : t0.degree < t1.degree
  det : Associated (r0 * t1 - r1 * t0) M

private theorem polyStepInv_step {M u r0 t0 r1 t1 : F[X]} {N : ℕ}
    (hinv : PolyStepInv M u r0 t0 r1 t1) (hlt : (N : WithBot ℕ) < r1.degree) :
    PolyStepInv M u r1 t1 (r0 % r1) (t0 - (r0 / r1) * t1) := by
  have hr1_nz : r1 ≠ 0 := fun h0 => by simp [h0] at hlt
  have hmod_eq : r0 % r1 = r0 - r1 * (r0 / r1) := EuclideanDomain.mod_eq_sub_mul_div r0 r1
  have hq_pos : 0 < (r0 / r1).degree := by
    apply (WithBot.add_lt_add_iff_left (degree_ne_bot.mpr hr1_nz)).mp
    simpa only [add_zero, degree_add_div hr1_nz hinv.r1_lt.le] using hinv.r1_lt
  have ht_mul : t1.degree < (r0 / r1 * t1).degree := by
    simpa only [degree_mul, zero_add] using
      WithBot.add_lt_add_right (ne_bot_of_gt hinv.t_deg) hq_pos
  have ht_next : t1.degree < (t0 - r0 / r1 * t1).degree := by
    rwa [degree_sub_eq_right_of_degree_lt (hinv.t_deg.trans ht_mul)]
  refine
    { r1_lt := Polynomial.degree_mod_lt r0 hr1_nz
      mod0 := hinv.mod1
      mod1 := ?_
      t_deg := ht_next
      det := ?_ }
  · rw [hmod_eq]
    have heq : r0 - r1 * (r0 / r1) - (t0 - (r0 / r1) * t1) * u =
        (r0 - t0 * u) - (r0 / r1) * (r1 - t1 * u) := by ring
    rw [heq]
    exact dvd_sub hinv.mod0 (dvd_mul_of_dvd_right hinv.mod1 _)
  · rw [hmod_eq, show r1 * (t0 - r0 / r1 * t1) - (r0 - r1 * (r0 / r1)) * t1 =
        -(r0 * t1 - r1 * t0) by ring, Associated.neg_left_iff]
    exact hinv.det

open Classical in
private theorem polyLoop_spec {M u r0 t0 r1 t1 : F[X]} {N : ℕ}
    (hinv : PolyStepInv M u r0 t0 r1 t1) :
    let st := polyLoop N r0 t0 r1 t1
    PolyStepInv M u st.r0 st.t0 st.r1 st.t1 ∧ st.r1.degree ≤ (N : WithBot ℕ) ∧
      ((N : WithBot ℕ) < r0.degree → (N : WithBot ℕ) < st.r0.degree) := by
  dsimp only
  rw [polyLoop]
  split_ifs with hlt
  · obtain ⟨hs, hle, hlast⟩ := polyLoop_spec (N := N) (polyStepInv_step hinv hlt)
    exact ⟨hs, hle, fun _ => hlast hlt⟩
  · exact ⟨hinv, not_lt.mp hlt, id⟩
termination_by r1.natDegree + (if r1 = 0 then 0 else 1)
decreasing_by
  simpa only [EuclideanDomain.mod_eq_zero] using
    polyMeasure_mod_lt (r0 := r0) (fun h0 => by simp [h0] at hlt)

open Classical in
/-- Extended-Euclidean rational-function reconstruction over `F[X]` modulo `M`. Returns `some p`
with `p.den.Monic`, `p.num.degree ≤ N`, `p.den.natDegree ≤ D`, `IsCoprime p.num p.den`,
`IsCoprime p.den M`, and `M ∣ p.num - p.den * u`, when the Euclidean sequence meets the bounds. -/
def reconstruct (M u : F[X]) (N D : ℕ) : Option (PolyRat F) :=
  if M = 0 then none
  else
    let st := polyLoop N M 0 (u % M) 1
    if st.t1.natDegree ≤ D ∧ IsUnit (EuclideanDomain.gcd st.t1 M) then
      let c := st.t1.leadingCoeff⁻¹
      some ⟨Polynomial.C c * st.r1, Polynomial.C c * st.t1⟩
    else
      none

private theorem initial_polyStepInv {M : F[X]} (hM : M ≠ 0) (u : F[X]) :
    PolyStepInv M u M 0 (u % M) 1 := by
  refine
    { r1_lt := Polynomial.degree_mod_lt u hM
      mod0 := by simp
      mod1 := ?_
      t_deg := by simp
      det := by simp }
  rw [one_mul, EuclideanDomain.mod_eq_sub_mul_div u M, sub_sub_cancel_left]
  exact dvd_neg.mpr (dvd_mul_right M _)

open Classical in
/-- Soundness of `PolyRat.reconstruct`. -/
theorem reconstruct_eq_some {M u : F[X]} {N D : ℕ} {p : PolyRat F}
    (hp : reconstruct M u N D = some p) :
    M ≠ 0 ∧ p.den.Monic ∧ p.num.degree ≤ N ∧ p.den.natDegree ≤ D ∧
      IsCoprime p.num p.den ∧ IsCoprime p.den M ∧ M ∣ p.num - p.den * u := by
  rw [reconstruct] at hp
  by_cases hM : M = 0
  · simp [hM] at hp
  simp only [hM, ↓reduceIte] at hp
  set st := polyLoop N M 0 (u % M) 1
  split_ifs at hp with hcond
  rcases hcond with ⟨htD, hgcd⟩
  have hspec := polyLoop_spec (N := N) (initial_polyStepInv hM u)
  change PolyStepInv M u st.r0 st.t0 st.r1 st.t1 ∧ st.r1.degree ≤ (N : WithBot ℕ) ∧ _ at hspec
  obtain ⟨hinv, hrN, _⟩ := hspec
  obtain rfl := Option.some.inj hp
  have hlc : st.t1.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (degree_ne_bot.mp (ne_bot_of_gt hinv.t_deg))
  have hc_ne := inv_ne_zero hlc
  have hCunit : IsUnit (C st.t1.leadingCoeff⁻¹) := isUnit_C.mpr hc_ne.isUnit
  have hcop_tM : IsCoprime st.t1 M := EuclideanDomain.gcd_isUnit_iff.mp hgcd
  have hcop_rt : IsCoprime st.r1 st.t1 := IsRelPrime.isCoprime fun _ hdr hdt =>
    hcop_tM.isUnit_of_dvd' hdt
      ((dvd_sub (dvd_mul_of_dvd_right hdt _) (dvd_mul_of_dvd_left hdr _)).trans hinv.det.dvd)
  refine ⟨hM, by rw [Monic, leadingCoeff_C_mul_of_isUnit hc_ne.isUnit, inv_mul_cancel₀ hlc],
    (degree_mul_le _ _).trans (by simpa only [degree_C hc_ne, zero_add] using hrN),
    by simpa only [natDegree_C_mul hc_ne] using htD,
    (isCoprime_mul_unit_left_left hCunit _ _).mpr
      ((isCoprime_mul_unit_left_left hCunit _ _).mpr hcop_rt.symm).symm,
    (isCoprime_mul_unit_left_left hCunit _ _).mpr hcop_tM,
    by simpa only [mul_sub, mul_assoc] using
      dvd_mul_of_dvd_right hinv.mod1 (C st.t1.leadingCoeff⁻¹)⟩

open Classical in
/-- Completeness of `PolyRat.reconstruct`: recovers `some p` whenever `N + D < M.natDegree`,
`p.den.Monic`, `IsCoprime p.num p.den`, `IsCoprime p.den M`, `p.num.degree ≤ N`,
`p.den.natDegree ≤ D`, and `M ∣ p.num - p.den * u`. -/
theorem reconstruct_of_eq {M u : F[X]} {N D : ℕ} {p : PolyRat F}
    (hMp : p.den.Monic) (hcp : IsCoprime p.num p.den) (hcM : IsCoprime p.den M)
    (hpn : p.num.degree ≤ N) (hpd : p.den.natDegree ≤ D) (hMdeg : N + D < M.natDegree)
    (hmod : M ∣ p.num - p.den * u) : reconstruct M u N D = some p := by
  have hM : M ≠ 0 := fun h0 => by simp [h0] at hMdeg
  rw [reconstruct, ite_eq_right hM]
  set st := polyLoop N M 0 (u % M) 1
  have hspec := polyLoop_spec (N := N) (initial_polyStepInv hM u)
  change PolyStepInv M u st.r0 st.t0 st.r1 st.t1 ∧ st.r1.degree ≤ (N : WithBot ℕ) ∧ _ at hspec
  obtain ⟨hinv, hrN, hprev⟩ := hspec
  have hN : (N : WithBot ℕ) < st.r0.degree := hprev (by
    rw [degree_eq_natDegree hM]
    exact_mod_cast (by omega : N < M.natDegree))
  have hdet : st.r0.degree + st.t1.degree = M.degree := by
    have hlt : (st.r1 * st.t0).degree < (st.r0 * st.t1).degree := by
      rw [degree_mul, degree_mul]
      exact (add_le_add hinv.r1_lt.le le_rfl).trans_lt
        (WithBot.add_lt_add_left (ne_bot_of_gt hinv.r1_lt) hinv.t_deg)
    simpa only [degree_sub_eq_left_of_degree_lt hlt, degree_mul] using
      degree_eq_degree_of_associated hinv.det
  have hcross : p.num * st.t1 = st.r1 * p.den :=
    mul_eq_mul_of_dvd_sub_of_degree_lt (q := ⟨st.r1, st.t1⟩) hmod hinv.mod1
      (hdet ▸ WithBot.add_lt_add_right (ne_bot_of_gt hinv.t_deg) (hpn.trans_lt hN))
      ((add_le_add hrN (degree_le_natDegree.trans (Nat.cast_le.mpr hpd))).trans_lt <| by
        rw [degree_eq_natDegree hM, ← Nat.cast_add]
        exact WithBot.coe_lt_coe.mpr hMdeg)
  obtain ⟨y, hy⟩ := hinv.det.dvd.trans
    (dvd_cross_of_same_residue (p := ⟨st.r0, st.t0⟩) hinv.mod0 hmod)
  have hb_eq : p.den = y * st.t1 := mul_left_cancel₀ (hinv.det.ne_zero_iff.mpr hM) <| by
    rw [← mul_assoc, ← hy]
    linear_combination st.t0 * hcross
  have ha_eq : p.num = y * st.r1 := mul_right_cancel₀ (degree_ne_bot.mp (ne_bot_of_gt hinv.t_deg))
    (by
      rw [hcross, hb_eq]
      ring)
  obtain ⟨c, hc, rfl⟩ := isUnit_iff.mp (hcp.isUnit_of_dvd' ⟨_, ha_eq⟩ ⟨_, hb_eq⟩)
  rw [ite_eq_left ⟨by simpa only [hb_eq, natDegree_C_mul hc.ne_zero] using hpd,
    EuclideanDomain.gcd_isUnit_iff.mpr
      (hcM.of_isCoprime_of_dvd_left ⟨C c, hb_eq.trans (mul_comm ..)⟩)⟩]
  have hlead : c * st.t1.leadingCoeff = 1 := by
    simpa only [hb_eq, leadingCoeff_C_mul_of_isUnit hc] using hMp.leadingCoeff
  dsimp only
  rw [inv_eq_of_mul_eq_one_left hlead, ← ha_eq, ← hb_eq]

end EuclideanReconstruction

section Cauchy

variable {F : Type*} [Field F]

open Classical in
/-- Cauchy rational-function interpolation from evaluations `vals : F → F` at nodes `s : Finset F`
via `Lagrange.interpolate` and `PolyRat.reconstruct`. -/
def cauchy (s : Finset F) (vals : F → F) (N D : ℕ) : Option (PolyRat F) :=
  reconstruct (∏ a ∈ s, (X - C a)) (Lagrange.interpolate s id vals) N D

private theorem dvd_prod_X_sub_C_iff {s : Finset F} {f : F[X]} :
    (∏ a ∈ s, (X - C a)) ∣ f ↔ ∀ a ∈ s, f.eval a = 0 := by
  simpa only [Lagrange.nodal_eq, id_eq] using
    (Lagrange.nodal_dvd_iff_eval_eq_zero (s := s) (v := id) (f := f)
      (fun _ _ _ _ hij => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij)))

open Classical in
private theorem isCoprime_prod_X_sub_C_iff {s : Finset F} {b : F[X]} :
    IsCoprime b (∏ a ∈ s, (X - C a)) ↔ ∀ a ∈ s, b.eval a ≠ 0 := by
  rw [IsCoprime.prod_right_iff]
  refine forall₂_congr fun a _ => ?_
  rw [isCoprime_comm, (irreducible_X_sub_C a).coprime_iff_not_dvd, dvd_iff_isRoot, IsRoot]

open Classical in
private theorem cauchy_eval_iff {s : Finset F} {vals : F → F} {p : PolyRat F} :
    (IsCoprime p.den (∏ a ∈ s, (X - C a)) ∧
      (∏ a ∈ s, (X - C a)) ∣ p.num - p.den * Lagrange.interpolate s id vals) ↔
    (∀ a ∈ s, p.den.eval a ≠ 0 ∧ p.num.eval a / p.den.eval a = vals a) := by
  rw [isCoprime_prod_X_sub_C_iff, dvd_prod_X_sub_C_iff, ← forall_and]
  refine forall_congr' fun a => imp_and.symm.trans (imp_congr_right fun ha =>
    and_congr_right fun hda => ?_)
  have hlag : (Lagrange.interpolate s id vals).eval a = vals a :=
    Lagrange.eval_interpolate_at_node vals Function.injective_id.injOn ha
  rw [eval_sub, eval_mul, sub_eq_zero, hlag, div_eq_iff hda, mul_comm]

open Classical in
/-- Soundness of `PolyRat.cauchy`: any output `p` satisfies `p.den.Monic`, `p.num.degree ≤ N`,
`p.den.natDegree ≤ D`, `p.den.eval a ≠ 0` and `p.num.eval a / p.den.eval a = vals a` for all
`a ∈ s`. -/
theorem cauchy_eq_some {s : Finset F} {vals : F → F} {N D : ℕ} {p : PolyRat F}
    (hp : cauchy s vals N D = some p) :
    p.den.Monic ∧ p.num.degree ≤ N ∧ p.den.natDegree ≤ D ∧ IsCoprime p.num p.den ∧
      ∀ a ∈ s, p.den.eval a ≠ 0 ∧ p.num.eval a / p.den.eval a = vals a := by
  obtain ⟨_, hmonic, hdegN, hdegD, hcop, hcM, hmod⟩ := reconstruct_eq_some hp
  exact ⟨hmonic, hdegN, hdegD, hcop, cauchy_eval_iff.mp ⟨hcM, hmod⟩⟩

open Classical in
/-- Completeness of `PolyRat.cauchy`: if `N + D < s.card`, `p.den.Monic`, `IsCoprime p.num p.den`,
`p.num.degree ≤ N`, `p.den.natDegree ≤ D`, and `p.den.eval a ≠ 0` with
`p.num.eval a / p.den.eval a = vals a` on all `a ∈ s`, then `cauchy s vals N D = some p`. -/
theorem cauchy_of_eq {s : Finset F} {vals : F → F} {N D : ℕ} {p : PolyRat F}
    (hMp : p.den.Monic) (hcp : IsCoprime p.num p.den) (hpn : p.num.degree ≤ N)
    (hpd : p.den.natDegree ≤ D) (hs : N + D < s.card)
    (heval : ∀ a ∈ s, p.den.eval a ≠ 0 ∧ p.num.eval a / p.den.eval a = vals a) :
    cauchy s vals N D = some p := by
  obtain ⟨hcM, hmod⟩ := cauchy_eval_iff.mpr heval
  exact reconstruct_of_eq hMp hcp hcM hpn hpd
    ((Lagrange.natDegree_nodal (s := s) (v := id)).symm ▸ hs) hmod

end Cauchy

end

end PolyRat

end Cslib.ForMathlib.Polynomial
