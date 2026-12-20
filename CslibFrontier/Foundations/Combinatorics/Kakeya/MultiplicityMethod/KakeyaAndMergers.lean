/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.Multiplicity
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-!
# Finite-Field Kakeya Bounds and Lagrange Curve Mergers

This module applies the multiplicity method (`Multiplicity`) to finite-field Kakeya sets and
Lagrange curve mergers:

* **Finite-field Kakeya bounds** (`IsKakeyaSet`, `card_kakeya_mul_choose_ge`,
  `card_kakeya_ge_dkss`): both the exact finite-multiplicity binomial bound (recovering [Dvir2009]
  at `m = ℓ = 1`) and the sharp asymptotic bound `(q ^ 2 / (2 * q - 1)) ^ n ≤ K.card` of
  [DvirKoppartySarafSudan2013].
* **Lagrange curve mergers and Curve-Kakeya** (`lagrangeCurvePoly`, `lagrangeCurveMerger`,
  `card_curveKakeya_ge_dkss`, `card_badSeeds_affineCurveMerger_le`): the Dvir–Wigderson Lagrange
  curve merger [DvirWigderson2011], the DKSS Curve-Kakeya lower bound
  [DvirKoppartySarafSudan2013], and the seeded affine curve-merger linear-independence bad-seed
  bound over an arbitrary finite base ring.

## Main definitions

* `Cslib.Combinatorics.Kakeya.IsKakeyaSet`: finite-field Kakeya set.
* `Cslib.Combinatorics.Kakeya.lagrangeCurvePoly`: coordinate polynomials of the Lagrange curve.
* `Cslib.Combinatorics.Kakeya.lagrangeCurveMerger`: Dvir–Wigderson Lagrange curve merger.

## Main results

* `Cslib.Combinatorics.Kakeya.false_of_eval_mvHasseDeriv_homogeneousComponent_eq_zero`:
  homogeneous-component vanishing contradiction.
* `Cslib.Combinatorics.Kakeya.card_kakeya_mul_choose_ge`,
  `Cslib.Combinatorics.Kakeya.card_kakeya_ge_dkss`: finite-multiplicity and sharp Kakeya bounds.
* `Cslib.Combinatorics.Kakeya.eval_lagrangeCurveMerger_node`,
  `Cslib.Combinatorics.Kakeya.natDegree_lagrangeCurvePoly_le`: Lagrange curve interpolation and
  degree bounds.
* `Cslib.Combinatorics.Kakeya.card_curveKakeya_ge_dkss`: DKSS Curve-Kakeya lower bound.
* `Cslib.Combinatorics.Kakeya.card_badSeeds_affineCurveMerger_le`: seeded affine curve-merger
  bad-seed bound.

## References

* [Z. Dvir, *On the Size of Kakeya Sets in Finite Fields*][Dvir2009]
* [Z. Dvir, S. Kopparty, S. Saraf, and M. Sudan, *Extensions to the Method of Multiplicities, with
  Applications to Kakeya Sets and Mergers*][DvirKoppartySarafSudan2013]
* [Z. Dvir and A. Wigderson, *Kakeya Sets, New Mergers, and Old Extractors*][DvirWigderson2011]
-/

public section

namespace Cslib.Combinatorics.Kakeya

open scoped BigOperators
open Finset
open Cslib.ForMathlib.MvPolynomial (affineLineHom coeff_affineLineHom_of_totalDegree_le
  homogeneousComponent_totalDegree_ne_zero natDegree_restrictAffineLine_le restrictAffineLine)

/-! ### 1. Shared binomial-to-asymptotic helpers -/

private theorem pow_succ_le_card_mul_pow_of_choose_le {K d m n : ℕ} (hm : 1 ≤ m)
    (h : Nat.choose (d + n) n ≤ K * Nat.choose (m + n - 1) n) :
    (d + 1) ^ n ≤ K * (m + n) ^ n := by
  calc
    (d + 1) ^ n ≤ (d + 1).ascFactorial n := Nat.pow_succ_le_ascFactorial (d + 1) n
    _ = n.factorial * Nat.choose (d + n) n := Nat.ascFactorial_eq_factorial_mul_choose d n
    _ ≤ K * (n.factorial * Nat.choose (m + n - 1) n) := by
      rw [← mul_left_comm]
      exact Nat.mul_le_mul_left n.factorial h
    _ ≤ K * (m + n - 1) ^ n := Nat.mul_le_mul_left _ (by
      rw [← Nat.ascFactorial_eq_factorial_mul_choose']
      simpa only [Nat.sub_add_cancel hm, Nat.sub_add_comm hm] using
        Nat.ascFactorial_le_pow_add (m - 1) n)
    _ ≤ K * (m + n) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ 1) n)

private theorem div_pow_le_of_mul_pow {a b c e C m : ℝ} {n : ℕ} (hm : 0 < m)
    (h : (a * m + b) ^ n ≤ C * (c * m + e) ^ n) :
    (a + b / m) ^ n ≤ C * (c + e / m) ^ n := by
  refine le_of_mul_le_mul_left ?_ (pow_pos hm n)
  rw [← mul_pow, mul_left_comm, ← mul_pow]
  have h1 : m * (a + b / m) = a * m + b := by field_simp [hm.ne']
  have h2 : m * (c + e / m) = c * m + e := by field_simp [hm.ne']
  rwa [h1, h2]

private theorem tendsto_add_div_pow (a b : ℝ) (n : ℕ) :
    Filter.Tendsto (fun m : ℕ => (a + b / (m : ℝ)) ^ n) Filter.atTop (nhds (a ^ n)) := by
  simpa only [add_zero] using
    (tendsto_const_nhds (x := a).add (tendsto_const_div_atTop_nhds_zero_nat b)).pow n

private theorem mul_card_le_natDegree_aeval_mvHasseDeriv {F : Type*} [Field F] {σ : Type*}
    {P : MvPolynomial σ F} {C : σ → Polynomial F} {S : Finset F} {m : ℕ} (α : σ →₀ ℕ)
    (hvan : ∀ t ∈ S, VanishesToOrder P (fun i => (C i).eval t) m)
    (hg : MvPolynomial.aeval C (mvHasseDeriv α P) ≠ 0) :
    (m - α.sum (fun _ k => k)) * S.card ≤ (MvPolynomial.aeval C (mvHasseDeriv α P)).natDegree := by
  calc
    _ = ∑ _t ∈ S, (m - α.sum (fun _ k => k)) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ t ∈ S, (MvPolynomial.aeval C (mvHasseDeriv α P)).rootMultiplicity t :=
      Finset.sum_le_sum fun t ht => (Polynomial.le_rootMultiplicity_iff hg).mpr
        (pow_X_sub_C_dvd_aeval_of_vanishesToOrder (mvHasseDeriv α P) C t
          (vanishesToOrder_mvHasseDeriv (hvan t ht) α))
    _ ≤ (MvPolynomial.aeval C (mvHasseDeriv α P)).natDegree :=
      Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree _ S

/-! ### 2. Finite-field Kakeya: finite-multiplicity and sharp DKSS bounds -/

section KakeyaBounds

/-- Finite-field Kakeya set: contains an affine line in every nonzero direction. -/
@[expose] def IsKakeyaSet {F : Type*} [Field F] {n : ℕ} (K : Finset (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ≠ 0 → ∃ a : Fin n → F, ∀ t : F, a + t • v ∈ K

private theorem kakeya_restrictAffineLine_eq_zero {F : Type*} [Field F] [Fintype F] {n d m ℓ : ℕ}
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) {P : MvPolynomial (Fin n) F}
    (hP_deg : P.totalDegree ≤ d) (hP_van : ∀ a ∈ K, VanishesToOrder P a m)
    (hd_line : ∀ j : ℕ, j < ℓ → d - j < (m - j) * Fintype.card F)
    {α : Fin n →₀ ℕ} (hα : α.sum (fun _ k => k) < ℓ) {v : Fin n → F} (hv : v ≠ 0) :
    ∃ a : Fin n → F, restrictAffineLine (mvHasseDeriv α P) a v = 0 := by
  classical
  obtain ⟨a, ha⟩ := hK v hv
  refine ⟨a, ?_⟩
  by_contra hg_ne
  have hsum : (m - α.sum (fun _ k => k)) * Fintype.card F ≤
      (restrictAffineLine (mvHasseDeriv α P) a v).natDegree := by
    simpa only [Finset.card_univ, restrictAffineLine, affineLineHom] using
      mul_card_le_natDegree_aeval_mvHasseDeriv (S := Finset.univ) α (fun t _ => by
        have hline : (fun i => (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X).eval t) =
            a + t • v := funext fun i => by simp [mul_comm (v i) t]
        exact hline.symm ▸ hP_van _ (ha t)) hg_ne
  have hg_deg : (restrictAffineLine (mvHasseDeriv α P) a v).natDegree ≤
      d - α.sum (fun _ k => k) :=
    (natDegree_restrictAffineLine_le _ _ _).trans
      ((totalDegree_mvHasseDeriv_le α P).trans (Nat.sub_le_sub_right hP_deg _))
  have hstrict := hd_line (α.sum (fun _ k => k)) hα
  omega

/-- **Homogeneous-component vanishing contradiction**: a nonzero polynomial `P` of total degree
`< r * |F|` in `n ≥ 1` variables cannot have every Hasse derivative of order `< r` (and `≤ deg P`)
of its top homogeneous component vanish on `Fⁿ \ {0}`. -/
theorem false_of_eval_mvHasseDeriv_homogeneousComponent_eq_zero
    {F : Type*} [Field F] [Fintype F] {n r : ℕ}
    (hn : 1 ≤ n) {P : MvPolynomial (Fin n) F} (hP_ne : P ≠ 0)
    (hP_deg : P.totalDegree < r * Fintype.card F)
    (hvan : ∀ α : Fin n →₀ ℕ, α.sum (fun _ k => k) < r → α.sum (fun _ k => k) ≤ P.totalDegree →
      ∀ v : Fin n → F, v ≠ 0 →
        (mvHasseDeriv α (MvPolynomial.homogeneousComponent P.totalDegree P)).eval v = 0) :
    False := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set D := P.totalDegree
  set PD := MvPolynomial.homogeneousComponent D P
  have hPD_hom : PD.IsHomogeneous D := MvPolynomial.homogeneousComponent_isHomogeneous D P
  have hPD_ne : PD ≠ 0 := homogeneousComponent_totalDegree_ne_zero hP_ne
  by_cases hD : D < r
  · obtain ⟨α, hα_mem⟩ := MvPolynomial.support_nonempty.mpr hPD_ne
    have hα_deg : α.sum (fun _ k => k) = D := by
      simpa [Finsupp.weight_apply] using hPD_hom (MvPolynomial.mem_support_iff.mp hα_mem)
    have hv₀ : (fun _ : Fin n => (1 : F)) ≠ 0 := fun h0 =>
      one_ne_zero (congrFun h0 ⟨0, by omega⟩)
    have h0 := hvan α (hα_deg ▸ hD) hα_deg.le (fun _ => 1) hv₀
    rw [mvHasseDeriv_homogeneous_eq_C hPD_hom hα_deg, MvPolynomial.eval_C] at h0
    exact MvPolynomial.mem_support_iff.mp hα_mem h0
  · have hrD : r ≤ D := Nat.le_of_not_lt hD
    have hPD_van : ∀ v : Fin n → F, VanishesToOrder PD v r := fun v α hα => by
      by_cases hv : v = 0
      · subst hv
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
          ← homogeneousComponent_mvHasseDeriv α P (hα.le.trans hrD),
          MvPolynomial.coeff_homogeneousComponent]
        exact ite_eq_right (by
          rw [map_zero]
          omega)
      · exact hvan α hα (hα.le.trans hrD) v hv
    have hle_pow : r * q * q ^ (n - 1) ≤ D * q ^ (n - 1) := by
      calc
        r * q * q ^ (n - 1) =
            ∑ _v ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)), r := by
          rw [Finset.sum_const, Fintype.card_piFinset_const, Finset.card_univ, smul_eq_mul,
            mul_assoc, ← pow_succ', Nat.sub_add_cancel hn, mul_comm]
        _ ≤ ∑ v ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)),
              vanishingMult PD v :=
          Finset.sum_le_sum fun v _ => (le_vanishingMult_iff hPD_ne v r).mpr (hPD_van v)
        _ ≤ PD.totalDegree * q ^ (n - 1) := by
          simpa only [Finset.card_univ] using
            sum_vanishingMult_piFinset_le hn hPD_ne (Finset.univ : Finset F)
        _ ≤ D * q ^ (n - 1) := Nat.mul_le_mul_right _ hPD_hom.totalDegree_le
    have hle_final : r * q ≤ D := Nat.le_of_mul_le_mul_right hle_pow (pow_pos (by omega) _)
    omega

/-- Exact finite-multiplicity Kakeya bound (recovering [Dvir2009] at `m = ℓ = 1` and feeding the
sharp bound of [DvirKoppartySarafSudan2013] as `m, ℓ → ∞`). -/
theorem card_kakeya_mul_choose_ge {F : Type*} [Field F] [Fintype F] {n m ℓ : ℕ}
    (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (hℓm : ℓ ≤ m) {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    Nat.choose (min (ℓ * Fintype.card F)
      (m * Fintype.card F - (ℓ - 1) * (Fintype.card F - 1)) - 1 + n) n ≤
      K.card * Nat.choose (m + n - 1) n := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set M := min (ℓ * q) (m * q - (ℓ - 1) * (q - 1))
  have hsub_le : (ℓ - 1) * (q - 1) + 1 ≤ m * q := by
    zify [hℓ, show 1 ≤ q by omega]
    nlinarith
  have hM_pos : 1 ≤ M := le_min (by nlinarith) (by omega)
  set d := M - 1
  have hd_lt_lq : d < ℓ * q := Nat.lt_of_lt_of_le (Nat.sub_lt hM_pos Nat.one_pos) (min_le_left _ _)
  have hd_line : ∀ j : ℕ, j < ℓ → d - j < (m - j) * q := fun j hj => by
    have hM_le : M ≤ m * q - (ℓ - 1) * (q - 1) := min_le_right _ _
    have hpos : 0 < (m - j) * q := Nat.mul_pos (by omega) (by omega)
    by_cases hjd : j ≤ d
    · dsimp only [d] at hjd ⊢
      zify [hjd, hℓ, show 1 ≤ q by omega, show j ≤ m by omega, hM_pos,
        show (ℓ - 1) * (q - 1) ≤ m * q by omega] at hM_le hj ⊢
      nlinarith
    · omega
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := exists_ne_zero_forall_vanishesToOrder hn K hlt
  refine false_of_eval_mvHasseDeriv_homogeneousComponent_eq_zero hn hP_ne
    (hP_deg.trans_lt hd_lt_lq) fun α hα hαD v hv => ?_
  obtain ⟨a, ha⟩ := kakeya_restrictAffineLine_eq_zero hK hP_deg hP_van hd_line hα hv
  have hcoeff := coeff_affineLineHom_of_totalDegree_le a v (mvHasseDeriv α P)
    (totalDegree_mvHasseDeriv_le α P)
  rw [← restrictAffineLine, MvPolynomial.aeval_eq_eval, ha, Polynomial.coeff_zero,
    homogeneousComponent_mvHasseDeriv α P hαD] at hcoeff
  exact hcoeff.symm

private theorem card_kakeya_ge_dkss_step {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) {k : ℕ} (hk : 1 ≤ k) :
    ((Fintype.card F : ℝ) ^ 2) ^ n ≤
      (K.card : ℝ) * ((2 * (Fintype.card F : ℝ) - 1) + (n : ℝ) / (k : ℝ)) ^ n := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set mk := k * (2 * q - 1)
  have hℓk : 1 ≤ k * q := by nlinarith
  have hbound := card_kakeya_mul_choose_ge hn hℓk
    (Nat.mul_le_mul_left k (show q ≤ 2 * q - 1 by omega)) hK
  have hmin : min (k * q * q) (mk * q - (k * q - 1) * (q - 1)) = k * q ^ 2 := by
    have h1 : (k * q - 1) * (q - 1) + k * q ^ 2 ≤ mk * q := by
      dsimp [mk]
      zify [hℓk, show 1 ≤ q by omega, show 1 ≤ 2 * q by omega]
      nlinarith
    rw [show k * q * q = k * q ^ 2 by ring]
    exact min_eq_left (by omega)
  rw [hmin] at hbound
  have hk1 : 1 ≤ k * q ^ 2 := by nlinarith
  have hnat : (k * q ^ 2) ^ n ≤ K.card * (mk + n) ^ n := by
    simpa only [Nat.sub_add_cancel hk1] using
      pow_succ_le_card_mul_pow_of_choose_le (Nat.mul_pos hk (by omega)) hbound
  have hreal : ((q : ℝ) ^ 2 * k + 0) ^ n ≤ (K.card : ℝ) * ((2 * (q : ℝ) - 1) * k + n) ^ n := by
    have hcast : ((mk : ℕ) : ℝ) = (2 * (q : ℝ) - 1) * k := by
      dsimp [mk]
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * q)]
      push_cast
      ring
    have hreal' : (((k * q ^ 2 : ℕ) : ℝ)) ^ n ≤ (K.card : ℝ) * (((mk + n : ℕ) : ℝ)) ^ n := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, hcast, mul_comm (k : ℝ), add_zero] using
      hreal'
  simpa only [zero_div, add_zero] using div_pow_le_of_mul_pow (by exact_mod_cast hk) hreal

/-- **Sharp DKSS finite-field Kakeya bound** [DvirKoppartySarafSudan2013]: every Kakeya set
`K ⊆ F ^ n` (`n ≥ 1`) satisfies `(|F| ^ 2 / (2 * |F| - 1)) ^ n ≤ K.card`. -/
theorem card_kakeya_ge_dkss {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    ((Fintype.card F : ℝ) ^ 2 / (2 * Fintype.card F - 1)) ^ n ≤ K.card := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hlim : ((q : ℝ) ^ 2) ^ n ≤ (K.card : ℝ) * (2 * (q : ℝ) - 1) ^ n :=
    ge_of_tendsto (tendsto_const_nhds.mul (tendsto_add_div_pow (2 * (q : ℝ) - 1) n n))
      (Filter.eventually_atTop.mpr ⟨1, fun _ hk => card_kakeya_ge_dkss_step hn hK hk⟩)
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos (by cast_linarith : (0 : ℝ) < 2 * q - 1) n)).mpr hlim

end KakeyaBounds

/-! ### 3. Lagrange curve mergers, DKSS Curve-Kakeya, and seeded affine curve mergers -/

section LagrangeCurveMerger

/-- Coordinate polynomials of the Lagrange curve through `r` points `x` at distinct interpolation
nodes `α` [DvirWigderson2011]. -/
@[expose] noncomputable def lagrangeCurvePoly {F : Type*} [Field F] {n r : ℕ}
    (α : Fin r ↪ F) (x : Fin r → Fin n → F) (j : Fin n) : Polynomial F :=
  Lagrange.interpolate Finset.univ α (fun i => x i j)

/-- Lagrange curve merger through `r` blocks at distinct nodes `α` [DvirWigderson2011]. -/
@[expose] noncomputable def lagrangeCurveMerger {F : Type*} [Field F] {n r : ℕ}
    (α : Fin r ↪ F) (x : Fin r → Fin n → F) (y : F) : Fin n → F :=
  fun j => (lagrangeCurvePoly α x j).eval y

/-- At interpolation node `α i₀`, the Lagrange curve merger recovers the `i₀`-th input block. -/
theorem eval_lagrangeCurveMerger_node {F : Type*} [Field F] {n r : ℕ}
    (α : Fin r ↪ F) (x : Fin r → Fin n → F) (i₀ : Fin r) :
    lagrangeCurveMerger α x (α i₀) = x i₀ := funext fun j =>
  Lagrange.eval_interpolate_at_node (fun i => x i j)
    (Set.injOn_of_injective α.injective) (Finset.mem_univ i₀)

/-- Each coordinate polynomial of `lagrangeCurvePoly` has degree at most `r - 1`. -/
theorem natDegree_lagrangeCurvePoly_le {F : Type*} [Field F] {n r : ℕ}
    (α : Fin r ↪ F) (x : Fin r → Fin n → F) (j : Fin n) :
    (lagrangeCurvePoly α x j).natDegree ≤ r - 1 := by
  unfold lagrangeCurvePoly
  have hlt := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin r)))
    (fun i => x i j) (Set.injOn_of_injective α.injective)
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  nat_degree

private theorem curveKakeya_vanishes_on_U {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r m ℓ d : ℕ} (hr : 2 ≤ r) (α : Fin r ↪ F) (i₀ : Fin r)
    {U K : Finset (Fin n → F)} {δ : ℝ} (hδq : (r - 1 : ℝ) < δ * Fintype.card F)
    (hcov : ∀ u ∈ U, ∃ x : Fin r → Fin n → F, x i₀ = u ∧
      δ * Fintype.card F ≤ #{y : F | lagrangeCurveMerger α x y ∈ K})
    (hℓm : ℓ ≤ m)
    (hA : (d : ℝ) * ((r : ℝ) - 1) + (ℓ : ℝ) * (δ * (Fintype.card F : ℝ) - ((r : ℝ) - 1)) <
      (m : ℝ) * (δ * (Fintype.card F : ℝ)))
    {P : MvPolynomial (Fin n) F} (hP_deg : P.totalDegree ≤ d)
    (hP_van : ∀ a ∈ K, VanishesToOrder P a m) :
    ∀ u ∈ U, VanishesToOrder P u (ℓ + 1) := by
  classical
  intro u hu β hβ
  have hβ_le : β.sum (fun _ c => c) ≤ ℓ := Nat.lt_succ_iff.mp hβ
  by_cases hzero : mvHasseDeriv β P = 0
  · rw [hzero, map_zero]
  · have hβ_le_d : β.sum (fun _ c => c) ≤ d := by
      by_contra hgt
      exact hzero (mvHasseDeriv_eq_zero_of_totalDegree_lt
        (hP_deg.trans_lt (Nat.lt_of_not_ge hgt)))
    obtain ⟨x, hx_i0, hx_cov⟩ := hcov u hu
    set g : Polynomial F := MvPolynomial.aeval (lagrangeCurvePoly α x) (mvHasseDeriv β P)
    have hg_zero : g = 0 := by
      by_contra hg_ne
      set Kx : Finset F := Finset.univ.filter fun y : F => lagrangeCurveMerger α x y ∈ K
      have hsum_le : (m - β.sum (fun _ c => c)) * Kx.card ≤ g.natDegree :=
        mul_card_le_natDegree_aeval_mvHasseDeriv β
          (fun y hy => hP_van _ (Finset.mem_filter.mp hy).2) hg_ne
      have hg_deg : g.natDegree ≤ (d - β.sum (fun _ c => c)) * (r - 1) :=
        (MvPolynomial.natDegree_aeval_le_mul (fun j => natDegree_lagrangeCurvePoly_le α x j)
          (mvHasseDeriv β P)).trans (Nat.mul_le_mul_right (r - 1)
          ((totalDegree_mvHasseDeriv_le β P).trans (Nat.sub_le_sub_right hP_deg _)))
      have hreal_le : ((m : ℝ) - ((β.sum (fun _ c => c) : ℕ) : ℝ)) * Kx.card ≤
          ((d : ℝ) - ((β.sum (fun _ c => c) : ℕ) : ℝ)) * (r - 1) := by
        have h := (Nat.cast_le (α := ℝ)).mpr (hsum_le.trans hg_deg)
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (hβ_le.trans hℓm),
          Nat.cast_sub hβ_le_d, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h
      cast_nlinarith
    have hev0 := congrArg (fun p => Polynomial.eval (α i₀) p) hg_zero
    rw [Polynomial.eval_zero, Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval] at hev0
    change MvPolynomial.eval (lagrangeCurveMerger α x (α i₀)) (mvHasseDeriv β P) = 0 at hev0
    rwa [eval_lagrangeCurveMerger_node, hx_i0] at hev0

private theorem curveKakeya_finite_choose_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r m ℓ d : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (α : Fin r ↪ F) (i₀ : Fin r)
    {U K : Finset (Fin n → F)} {δ : ℝ} (hδq : (r - 1 : ℝ) < δ * Fintype.card F)
    (hcov : ∀ u ∈ U, ∃ x : Fin r → Fin n → F, x i₀ = u ∧
      δ * Fintype.card F ≤ #{y : F | lagrangeCurveMerger α x y ∈ K})
    (hℓm : ℓ ≤ m)
    (hA : (d : ℝ) * ((r : ℝ) - 1) + (ℓ : ℝ) * (δ * (Fintype.card F : ℝ) - ((r : ℝ) - 1)) <
      (m : ℝ) * (δ * (Fintype.card F : ℝ)))
    (hB : (d : ℝ) < ((ℓ + 1 : ℕ) : ℝ) * ((U.card : ℝ) / (Fintype.card F : ℝ) ^ (n - 1))) :
    Nat.choose (d + n) n ≤ K.card * Nat.choose (m + n - 1) n := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqnm1_pos : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos (by cast_linarith) (n - 1)
  by_contra hlt
  push Not at hlt
  obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := exists_ne_zero_forall_vanishesToOrder hn K hlt
  have hU_van := curveKakeya_vanishes_on_U hr α i₀ hδq hcov hℓm hA hP_deg hP_van
  have hsum_ge : (ℓ + 1) * U.card ≤
      ∑ a ∈ Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset F)), vanishingMult P a :=
    (by rw [Finset.sum_const, smul_eq_mul, mul_comm] :
        (ℓ + 1) * U.card = ∑ _u ∈ U, (ℓ + 1)).trans_le
      ((Finset.sum_le_sum fun u hu =>
          (le_vanishingMult_iff hP_ne u (ℓ + 1)).mpr (hU_van u hu)).trans
        (Finset.sum_le_sum_of_subset fun _ _ =>
          Fintype.mem_piFinset.mpr fun _ => Finset.mem_univ _))
  have hsz := sum_vanishingMult_piFinset_le hn hP_ne (Finset.univ : Finset F)
  rw [Finset.card_univ] at hsz
  have hreal_ineq : ((ℓ + 1 : ℕ) : ℝ) * U.card ≤ (d : ℝ) * (q : ℝ) ^ (n - 1) := by
    exact_mod_cast hsum_ge.trans (hsz.trans (Nat.mul_le_mul_right _ hP_deg))
  have hle_d : ((ℓ + 1 : ℕ) : ℝ) * ((U.card : ℝ) / (q : ℝ) ^ (n - 1)) ≤ (d : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hqnm1_pos]
    exact hreal_ineq
  linarith

private theorem curveKakeya_floor_params {r m : ℕ} {δ q γq t ρ : ℝ}
    (hr1 : 0 < (r : ℝ) - 1) (hδq : (r : ℝ) - 1 < δ * q) (hγq : 1 ≤ γq)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hρ : ρ = t * γq)
    (hbal : ρ * ((r : ℝ) - 1) + t * (δ * q - ((r : ℝ) - 1)) = δ * q)
    (hm : 1 ≤ m) (hρm : 2 ≤ ρ * m) :
    let ℓ : ℕ := Nat.floor (t * m)
    let d : ℕ := Nat.floor (ρ * m) - 1
    ℓ ≤ m ∧ ρ * m - 1 < (d + 1 : ℕ) ∧
      (d : ℝ) * (r - 1) + ℓ * (δ * q - (r - 1)) < m * (δ * q) ∧
      (d : ℝ) < ((ℓ + 1 : ℕ) : ℝ) * γq := by
  intro ℓ d
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ_pos : (0 : ℝ) < ρ := hρ ▸ mul_pos ht0 (by linarith)
  have hℓ_le : (ℓ : ℝ) ≤ t * m := Nat.floor_le (mul_nonneg ht0.le hm_pos.le)
  have htm_lt : t * m < ((ℓ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one (t * m)
  have hfl_ge2 : 2 ≤ Nat.floor (ρ * m) := Nat.le_floor hρm
  have hd_real : (d : ℝ) = (Nat.floor (ρ * m) : ℝ) - 1 := by
    dsimp [d]
    rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor (ρ * m)), Nat.cast_one]
  have hd_lt : (d : ℝ) < ρ * m := by linarith [Nat.floor_le (mul_nonneg hρ_pos.le hm_pos.le)]
  have hd_gt : ρ * m - 1 < ((d + 1 : ℕ) : ℝ) := by cast_linarith [Nat.lt_floor_add_one (ρ * m)]
  refine ⟨by exact_mod_cast (hℓ_le.trans (by nlinarith) : (ℓ : ℝ) ≤ m), hd_gt, ?_, ?_⟩
  · have h3 : ρ * m * (r - 1) + t * m * (δ * q - (r - 1)) = m * (δ * q) := by
      rw [show ρ * m * (r - 1) + t * m * (δ * q - (r - 1)) =
        m * (ρ * (r - 1) + t * (δ * q - (r - 1))) by ring, hbal]
    nlinarith [mul_lt_mul_of_pos_right hd_lt hr1,
      mul_le_mul_of_nonneg_right hℓ_le (show (0 : ℝ) ≤ δ * q - (r - 1) by linarith)]
  · nlinarith [mul_lt_mul_of_pos_right htm_lt (by linarith : (0 : ℝ) < γq)]

/-- **DKSS Curve-Kakeya lower bound** ([DvirWigderson2011]; [DvirKoppartySarafSudan2013]). -/
theorem card_curveKakeya_ge_dkss {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (α : Fin r ↪ F) (i₀ : Fin r)
    {U K : Finset (Fin n → F)} {δ : ℝ} (hδ0 : 0 < δ)
    (hδq : (r - 1 : ℝ) < δ * Fintype.card F)
    (hU : (Fintype.card F : ℝ) ^ (n - 1) ≤ U.card)
    (hcov : ∀ u ∈ U, ∃ x : Fin r → Fin n → F, x i₀ = u ∧
      δ * Fintype.card F ≤ #{y : F | lagrangeCurveMerger α x y ∈ K}) :
    let γ : ℝ := (U.card : ℝ) / (Fintype.card F : ℝ) ^ n
    (γ * δ * (Fintype.card F : ℝ) ^ 2 /
      (δ * Fintype.card F + (γ * Fintype.card F - 1) * (r - 1))) ^ n ≤ K.card := by
  intro γ
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < q := by cast_linarith
  have hqnm1_pos : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hq_pos (n - 1)
  have hγq : γ * q = (U.card : ℝ) / (q : ℝ) ^ (n - 1) := by
    dsimp [γ]
    rw [show (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
    field_simp [hq_pos.ne', hqnm1_pos.ne']
  have hγq_ge1 : (1 : ℝ) ≤ γ * q := hγq.symm ▸ (one_le_div hqnm1_pos).mpr hU
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by cast_linarith
  set D_den : ℝ := δ * q + (γ * q - 1) * (r - 1)
  have hD_pos : (0 : ℝ) < D_den := by
    nlinarith [mul_pos hδ0 hq_pos, mul_nonneg (show (0 : ℝ) ≤ γ * q - 1 by linarith) hr1_pos.le]
  set t : ℝ := δ * q / D_den
  have ht_pos : (0 : ℝ) < t := div_pos (mul_pos hδ0 hq_pos) hD_pos
  have ht_le1 : t ≤ 1 := (div_le_one hD_pos).mpr (by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ γ * q - 1 by linarith) hr1_pos.le])
  set ρ : ℝ := γ * δ * (q : ℝ) ^ 2 / D_den
  have hρ_eq : ρ = t * (γ * q) := by
    dsimp [ρ, t, D_den]
    ring
  have hρ_pos : (0 : ℝ) < ρ := hρ_eq ▸ mul_pos ht_pos (by linarith)
  have hbal : ρ * (r - 1) + t * (δ * q - (r - 1)) = δ * q := by
    have hmul : t * D_den = δ * q := div_mul_cancel₀ _ hD_pos.ne'
    dsimp [D_den] at hmul
    rw [hρ_eq]
    linarith
  refine le_of_tendsto_of_tendsto (tendsto_add_div_pow ρ (-1) n)
    (by simpa only [one_pow, mul_one] using
      tendsto_const_nhds (x := (K.card : ℝ)).mul (tendsto_add_div_pow 1 n n))
    (Filter.eventually_atTop.mpr ⟨Nat.ceil (2 / ρ) + 1, fun m hm => ?_⟩)
  have hm1 : 1 ≤ m := by omega
  have hρm : (2 : ℝ) ≤ ρ * m := (div_le_iff₀' hρ_pos).mp
    ((Nat.le_ceil (2 / ρ)).trans (Nat.cast_le.mpr (Nat.le_of_succ_le hm)))
  obtain ⟨hℓm, hd_gt, hA, hB⟩ := curveKakeya_floor_params hr1_pos hδq hγq_ge1 ht_pos ht_le1 hρ_eq
    hbal hm1 hρm
  have hlow : (ρ * m + -1) ^ n ≤ (K.card : ℝ) * (1 * m + n) ^ n := by
    rw [one_mul, ← sub_eq_add_neg]
    exact (pow_le_pow_left₀ (by linarith) hd_gt.le n).trans (by
      exact_mod_cast pow_succ_le_card_mul_pow_of_choose_le hm1
        (curveKakeya_finite_choose_le hn hr α i₀ hδq hcov hℓm hA (hγq ▸ hB)))
  exact div_pow_le_of_mul_pow (by cast_linarith) hlow

/-- **Seeded affine curve-merger dimension bound**: over any finite base ring `K` acting on `F`,
if `v 0 i₀, …, v (k - 1) i₀` are `K`-linearly independent, then at most
`(r - 1) * (Fintype.card K ^ k - 1)` seeds `y ∈ F` destroy their `K`-linear independence under
`lagrangeCurveMerger` [DvirWigderson2011]. -/
theorem card_badSeeds_affineCurveMerger_le {K F : Type*} [CommRing K] [Fintype K]
    [Field F] [Fintype F] [Algebra K F] {r k : ℕ} (α : Fin r ↪ F) (i₀ : Fin r)
    (v : Fin k → Fin r → F) (hind : LinearIndependent K (fun a => v a i₀)) :
    letI := Classical.propDecidable
    #{y : F | ¬ LinearIndependent K
        (fun a => lagrangeCurveMerger (n := 1) α (fun i _ => v a i) y 0)} ≤
      (r - 1) * (Fintype.card K ^ k - 1) := by
  classical
  let coeffs : Finset (Fin k → K) := Finset.univ.erase 0
  let polyOf : (Fin k → K) → Polynomial F := fun c =>
    ∑ a : Fin k, Polynomial.C (algebraMap K F (c a)) *
      lagrangeCurvePoly (n := 1) α (fun i _ => v a i) 0
  have hpoly_eval : ∀ c y, (polyOf c).eval y =
      ∑ a : Fin k, c a • lagrangeCurveMerger (n := 1) α (fun i _ => v a i) y 0 := fun c y => by
    simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Algebra.smul_def, lagrangeCurveMerger]
  refine (Finset.card_le_card (t := coeffs.biUnion fun c =>
      Finset.univ.filter fun y => (polyOf c).eval y = 0) fun y hy => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Fintype.linearIndependent_iff] at hy
    push Not at hy
    obtain ⟨c, hsum, a, ha⟩ := hy
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_erase.mpr
      ⟨fun h0 => ha (by rw [h0, Pi.zero_apply]), Finset.mem_univ c⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, by rw [hpoly_eval, hsum]⟩⟩).trans ?_
  calc
    (coeffs.biUnion fun c => Finset.univ.filter fun y => (polyOf c).eval y = 0).card
        ≤ ∑ c ∈ coeffs, (Finset.univ.filter fun y => (polyOf c).eval y = 0).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ coeffs, (r - 1) := Finset.sum_le_sum fun c hc =>
      (Polynomial.card_filter_eval_eq_zero_le (fun h0 =>
        (Finset.mem_erase.mp hc).1 (funext (Fintype.linearIndependent_iff.mp hind c (by
          have hev := congrArg (fun p => Polynomial.eval (α i₀) p) h0
          rw [hpoly_eval, Polynomial.eval_zero] at hev
          simpa only [eval_lagrangeCurveMerger_node] using hev)))) _).trans (by
        have _ (a : Fin k) := natDegree_lagrangeCurvePoly_le (n := 1) α (fun i _ => v a i) 0
        nat_degree)
    _ = (r - 1) * (Fintype.card K ^ k - 1) := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, mul_comm]

end LagrangeCurveMerger

end Cslib.Combinatorics.Kakeya
