/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CountingHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Jensen collinearity engine for linear-code proximity gaps

Provides the shared algebraic-combinatorial core driving both the positive weighted Mutual
Correlated Agreement theorems and the universal relaxed correlated-agreement ceiling, together
with shared polynomial evaluation-moment and curve-agreement helpers:

1. Global convexity of the truncated falling factorial `fallingMax k x = ∏_{j < k} max 0 (x - j)`
   and the discrete Jensen inequality `jensen_choose_sum` for coordinatewise binomial counts
   `∑_i C(g i, k)`.
2. Double-counting of shared curve-agreement counts (`sum_sharedAgree_powersetCard`).
3. Coordinatewise Lagrange codeword-tuple interpolation (`lagrangeCodeTuple`), polynomial moment
   expansion (`sum_mul_poly_eval_eq_sum_coeff`), the `(r + 2)`-point Lagrange collinearity criterion
   (`collinear_of_shared_agree_gt`), and the weighted double-counting upgrade to weighted
   correlated agreement (`corrAgreeWt_of_collinear_subset`).

## Main definitions

* `Cslib.Code.LinearCodeIOPP.fallingMax`: truncated falling factorial `∏_{j < k} max 0 (x - j)`.
* `Cslib.Code.LinearCodeIOPP.lagrangeCodeTuple`: Lagrange codeword-valued polynomial interpolant
  on a finite node set `R ⊆ F`.

## Main results

* `Cslib.Code.LinearCodeIOPP.fallingMax_convexOn`, `Cslib.Code.LinearCodeIOPP.fallingMax_natCast`,
  `Cslib.Code.LinearCodeIOPP.jensen_choose_sum`: global convexity of truncated falling factorials
  and discrete Jensen averaging for binomial counts.
* `Cslib.Code.LinearCodeIOPP.sum_sharedAgree_powersetCard`: double-counting identity for shared
  curve-agreement sets across `k`-subsets of challenges.
* `Cslib.Code.LinearCodeIOPP.sum_mul_poly_eval_eq_sum_coeff`: polynomial evaluation-moment
  expansion identity.
* `Cslib.Code.LinearCodeIOPP.collinear_of_shared_agree_gt`,
  `Cslib.Code.LinearCodeIOPP.corrAgreeWt_of_collinear_subset`: `(r + 2)`-tuple Lagrange
  collinearity and weighted correlated agreement upgrade.
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- Every point on a curve spanned by codewords of `C` lies in `C`. -/
theorem curveEval_mem_of_mem {F ι : Type*} [Field F] {C : Submodule F (ι → F)} {r : ℕ}
    {v : Fin (r + 1) → ι → F} (hv : ∀ j, v j ∈ C) (β : F) :
    curveEval v β ∈ C := by
  convert C.sum_mem (t := (Finset.univ : Finset (Fin (r + 1))))
    fun j _ => C.smul_mem (β ^ (j : ℕ)) (hv j)
  ext i
  simp only [curveEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Expanding a weighted polynomial evaluation sum `∑ i, μ i * P.eval (α i)` in terms of the
weighted power moments `∑ i, μ i * (α i)^m` for `P.natDegree < k`. -/
theorem sum_mul_poly_eval_eq_sum_coeff {F ι : Type*} [CommSemiring F] [Fintype ι]
    {k : ℕ} (μ α : ι → F) (P : Polynomial F) (hP : P.natDegree < k) :
    ∑ i : ι, μ i * P.eval (α i) =
      ∑ m : Fin k, P.coeff (m : ℕ) * ∑ i : ι, μ i * (α i) ^ (m : ℕ) := by
  simp only [Polynomial.eval_eq_sum_range' hP, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-- Truncated falling-factorial function `x ↦ ∏_{j < k} max 0 (x - j)`. -/
@[expose] def fallingMax (k : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.range k, max (0 : ℝ) (x - (j : ℝ))

/-- `fallingMax k x` is everywhere nonnegative. -/
theorem fallingMax_nonneg (k : ℕ) (x : ℝ) : 0 ≤ fallingMax k x :=
  Finset.prod_nonneg (fun _ _ => le_max_left _ _)

/-- `fallingMax k` is monotone nondecreasing on `ℝ`. -/
theorem fallingMax_mono (k : ℕ) : Monotone (fallingMax k) :=
  fun _ _ hxy => Finset.prod_le_prod₀ (fun _ _ => le_max_left _ _)
    (fun _ _ => max_le_max_left 0 (sub_le_sub_right hxy _))

private lemma convexOn_mul_of_nonneg_mono {g h : ℝ → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hgm : Monotone g) (hhm : Monotone h)
    (hgc : ConvexOn ℝ Set.univ g) (hhc : ConvexOn ℝ Set.univ h) :
    ConvexOn ℝ Set.univ (fun x => g x * h x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 := hgc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have h2 := hhc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  have hcheb : 0 ≤ (g x - g y) * (h x - h y) := by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hgm hxy)) (sub_nonpos.mpr (hhm hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hgm hyx)) (sub_nonneg.mpr (hhm hyx))
  have hdiff : a * (g x * h x) + b * (g y * h y) - (a * g x + b * g y) * (a * h x + b * h y) =
      a * b * ((g x - g y) * (h x - h y)) := by
    rw [show a = 1 - b by linarith]
    ring
  linarith [mul_le_mul h1 h2 (hh0 _) (add_nonneg (mul_nonneg ha (hg0 x)) (mul_nonneg hb (hg0 y))),
    mul_nonneg (mul_nonneg ha hb) hcheb]

/-- `fallingMax k` is globally convex on `ℝ`. -/
theorem fallingMax_convexOn (k : ℕ) : ConvexOn ℝ Set.univ (fallingMax k) := by
  induction k with
  | zero =>
    rw [show fallingMax 0 = fun _ => (1 : ℝ) from funext fun _ => Finset.prod_empty]
    exact convexOn_const (1 : ℝ) convex_univ
  | succ k ih =>
    have hmax : ConvexOn ℝ Set.univ (fun x : ℝ => max (0 : ℝ) (x - (k : ℝ))) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab => by
        simp only [smul_eq_mul]
        exact max_le
          (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _)))
          (by nlinarith [le_max_right (0 : ℝ) (x - k), le_max_right (0 : ℝ) (y - k)])⟩
    rw [show fallingMax (k + 1) = fun x => fallingMax k x * max (0 : ℝ) (x - (k : ℝ)) from
      funext fun _ => Finset.prod_range_succ _ _]
    exact convexOn_mul_of_nonneg_mono (fallingMax_nonneg k) (fun _ => le_max_left _ _)
      (fallingMax_mono k) (fun _ _ hxy => max_le_max_left 0 (sub_le_sub_right hxy _)) ih hmax

/-- On natural numbers `m ≥ k`, `fallingMax k m = ∏_{j < k} (m - j)`. -/
theorem fallingMax_natCast_eq_prod {k m : ℕ} (hkm : k ≤ m) :
    fallingMax k (m : ℝ) = ∏ j ∈ Finset.range k, ((m : ℝ) - (j : ℝ)) :=
  Finset.prod_congr rfl fun _ hj => max_eq_right <| sub_nonneg.mpr <|
    Nat.cast_le.mpr <| (Finset.mem_range.mp hj).le.trans hkm

/-- On natural numbers `m`, `fallingMax k m = k! * C(m, k)`. -/
theorem fallingMax_natCast (k m : ℕ) :
    fallingMax k (m : ℝ) = ((Nat.factorial k : ℕ) : ℝ) * ((Nat.choose m k : ℕ) : ℝ) := by
  by_cases hkm : k ≤ m
  · rw [fallingMax_natCast_eq_prod hkm, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun _ hj =>
      (Nat.cast_sub <| (Finset.mem_range.mp hj).le.trans hkm).symm
  · have hmlt : m < k := Nat.lt_of_not_ge hkm
    rw [Nat.choose_eq_zero_of_lt hmlt, Nat.cast_zero, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hmlt) (by simp only [sub_self, max_self])

/-- Discrete Jensen inequality for binomial counts `∑_{i ∈ ι} C(g i, k)`. -/
theorem jensen_choose_sum {ι : Type*} [Fintype ι] (hn : 0 < Fintype.card ι)
    (k : ℕ) (g : ι → ℕ) (μ : ℝ) (hμ : μ ≤ (∑ i : ι, (g i : ℝ)) / (Fintype.card ι : ℝ)) :
    (Fintype.card ι : ℝ) * fallingMax k μ ≤
      ((Nat.factorial k : ℕ) : ℝ) * (∑ i : ι, ((Nat.choose (g i) k : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hn
  have hconv := (fallingMax_convexOn k).map_sum_le (t := Finset.univ)
    (w := fun _ => (Fintype.card ι : ℝ)⁻¹) (p := fun i => (g i : ℝ))
    (fun _ _ => by positivity)
    (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, fallingMax_natCast, ← Finset.mul_sum] at hconv
  simp only [inv_mul_eq_div] at hconv
  exact (le_div_iff₀' hn_pos).mp ((fallingMax_mono k hμ).trans hconv)

/-- Bernoulli-type lower bound `(a - x)^k ≥ a^k - k * x` for `0 ≤ x ≤ a ≤ 1`. -/
theorem pow_sub_ge_sub_mul {a x : ℝ} (hx0 : 0 ≤ x) (hxa : x ≤ a) (ha1 : a ≤ 1) :
    ∀ k : ℕ, a ^ k - (k : ℝ) * x ≤ (a - x) ^ k
  | 0 => by simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, le_refl]
  | k + 1 => by
    have ih := pow_sub_ge_sub_mul hx0 hxa ha1 k
    have hak1 : a ^ k ≤ 1 := pow_le_one₀ (by linarith) ha1
    have h1 : (a - x) * (a ^ k - (k : ℝ) * x) ≤ (a - x) ^ (k + 1) :=
      pow_succ' (a - x) k ▸ mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hxa)
    have hdiff : (a - x) * (a ^ k - (k : ℝ) * x) - (a ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * x) =
        x * (1 - a ^ k) + (k : ℝ) * x * (1 - a) + (k : ℝ) * x ^ 2 := by
      push_cast
      ring
    linarith [show 0 ≤ x * (1 - a ^ k) + (k : ℝ) * x * (1 - a) + (k : ℝ) * x ^ 2 by positivity]

/-- Double-counting identity for shared curve-agreement counts across `k`-subsets of `S`. -/
theorem sum_sharedAgree_powersetCard {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {r k : ℕ} (u : Fin (r + 1) → ι → F) (c : F → ι → F) (S : Finset F) :
    ∑ T ∈ S.powersetCard k,
        (Finset.univ.filter (fun i : ι => ∀ β ∈ T, curveEval u β i = c β i)).card =
      ∑ i : ι, Nat.choose (S.filter (fun β => curveEval u β i = c β i)).card k := by
  classical
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.card_filter, ← Finset.card_filter, ← Finset.card_powersetCard]
  congr 1
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff]
  grind

/-- Lagrange codeword-valued polynomial interpolant of `c : F → ι → F` on a finite set `R ⊆ F` of
size `r + 1`. -/
@[expose] noncomputable def lagrangeCodeTuple {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} (R : Finset F) (c : F → ι → F) : Fin (r + 1) → ι → F :=
  fun j i => (Lagrange.interpolate R id (fun β => c β i)).coeff (j : ℕ)

/-- Every coordinate component of `lagrangeCodeTuple R c` lies in `C` whenever `c β ∈ C` for
all `β ∈ R`. -/
theorem lagrangeCodeTuple_mem {F ι : Type*} [Field F] [DecidableEq F]
    {C : Submodule F (ι → F)} {r : ℕ} (R : Finset F) (c : F → ι → F)
    (hc : ∀ β ∈ R, c β ∈ C) (j : Fin (r + 1)) :
    lagrangeCodeTuple (r := r) R c j ∈ C := by
  convert C.sum_mem fun β hβ => C.smul_mem ((Lagrange.basis R id β).coeff (j : ℕ)) (hc β hβ)
  ext i
  simp only [lagrangeCodeTuple, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Evaluating the degree-`r` curve of `lagrangeCodeTuple R c` at `x` equals evaluating the
coordinatewise Lagrange interpolant at `x`. -/
theorem curveEval_lagrangeCodeTuple {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} {R : Finset F} (hR : R.card = r + 1) (c : F → ι → F) (x : F) (i : ι) :
    curveEval (lagrangeCodeTuple (r := r) R c) x i =
      (Lagrange.interpolate R id (fun β => c β i)).eval x := by
  set P := Lagrange.interpolate R id (fun β => c β i)
  have hnat : P.natDegree < r + 1 := by
    by_cases hP : P = 0
    · simp only [hP, Polynomial.natDegree_zero, Nat.zero_lt_succ]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hP).mpr
        (hR ▸ Lagrange.degree_interpolate_lt _ (Set.injOn_id _))
  rw [Polynomial.eval_eq_sum_range' hnat, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- `curveEval (lagrangeCodeTuple R c)` reproduces `c β` at every node `β ∈ R`. -/
theorem curveEval_lagrangeCodeTuple_at_node {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} {R : Finset F} (hR : R.card = r + 1) (c : F → ι → F) {β : F} (hβ : β ∈ R) :
    curveEval (lagrangeCodeTuple (r := r) R c) β = c β := by
  ext i
  rw [curveEval_lagrangeCodeTuple hR c β i]
  exact Lagrange.eval_interpolate_at_node (fun γ => c γ i) (Set.injOn_id _) hβ

/-- Any `u : Fin (r + 1) → ι → F` is reconstructed identically by Lagrange interpolation on any
`(r + 1)`-element set `R`. -/
theorem lagrange_interpolate_curveEval {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} {R : Finset F} (hR : R.card = r + 1) (u : Fin (r + 1) → ι → F) (i : ι) :
    Lagrange.interpolate R id (fun β => curveEval u β i) =
      ∑ j : Fin (r + 1), Polynomial.C (u j i) * Polynomial.X ^ (j : ℕ) := by
  set Q : Polynomial F := ∑ j : Fin (r + 1), Polynomial.C (u j i) * Polynomial.X ^ (j : ℕ)
  have hdeg : Q.degree < R.card := by
    rw [hR]
    refine (Polynomial.degree_sum_le _ _).trans_lt <|
      (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j _ =>
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr j.isLt)
  have heval : ∀ β, Q.eval β = curveEval u β i := fun β => by
    simp only [Q, curveEval, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simpa only [heval, id_eq] using
    (Lagrange.eq_interpolate (s := R) (v := id) (Set.injOn_id _) hdeg).symm

/-- If `curveEval u β i = c β i` on all `r + 1` nodes `β ∈ R`, then the Lagrange interpolant
recovers every coefficient `u j i`. -/
theorem lagrange_coeff_eq_of_agree {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} {R : Finset F} (hR : R.card = r + 1) (u : Fin (r + 1) → ι → F)
    (c : F → ι → F) (i : ι) (hi : ∀ β ∈ R, curveEval u β i = c β i) (j : Fin (r + 1)) :
    u j i = lagrangeCodeTuple (r := r) R c j i := by
  have hinterp : Lagrange.interpolate R id (fun β => c β i) =
      ∑ j' : Fin (r + 1), Polynomial.C (u j' i) * Polynomial.X ^ (j' : ℕ) := by
    rw [← lagrange_interpolate_curveEval hR u i, Lagrange.interpolate_apply,
      Lagrange.interpolate_apply]
    exact Finset.sum_congr rfl fun β hβ => by rw [hi β hβ]
  simp only [lagrangeCodeTuple, hinterp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, ← Fin.ext_iff, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Key collinearity criterion: if `T` has `r + 2` distinct points and `c` agrees with `curveEval u`
on strictly more than `n - d` shared coordinates across all `β ∈ T`, then `c` is a single
degree-`≤ r` codeword curve on all of `T`. -/
theorem collinear_of_shared_agree_gt {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {d r : ℕ} (hmin : (d : ℕ∞) ≤ minDist (C : Set (ι → F)))
    (u : Fin (r + 1) → ι → F) (c : F → ι → F)
    (T : Finset F) (_hT : T.card = r + 2) (hc : ∀ β ∈ T, c β ∈ C)
    (hagree : Fintype.card ι - d <
      (Finset.univ.filter (fun i => ∀ β ∈ T, curveEval u β i = c β i)).card) :
    ∀ R ⊆ T, R.card = r + 1 → ∀ β ∈ T, c β = curveEval (lagrangeCodeTuple (r := r) R c) β := by
  classical
  intro R hRT hR β hβT
  set v := lagrangeCodeTuple (r := r) R c
  set A := Finset.univ.filter (fun i : ι => ∀ γ ∈ T, curveEval u γ i = c γ i)
  have hdiff_mem : c β - curveEval v β ∈ C :=
    C.sub_mem (hc β hβT) (curveEval_mem_of_mem
      (fun j => lagrangeCodeTuple_mem R c (fun γ hγ => hc γ (hRT hγ)) j) β)
  have hsub : Finset.univ.filter (fun i : ι => (c β - curveEval v β) i ≠ (0 : ι → F) i) ⊆ Aᶜ :=
    fun i hi => Finset.mem_compl.mpr fun hA => (Finset.mem_filter.mp hi).2 <| by
      have h := (Finset.mem_filter.mp hA).2
      simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero, curveEval, ← h β hβT]
      exact Finset.sum_congr rfl fun j _ => by
        rw [lagrange_coeff_eq_of_agree hR u c i (fun γ hγ => h γ (hRT hγ)) j]
  have hwt : hammingDist (c β - curveEval v β) 0 < d := by
    have hle : hammingDist (c β - curveEval v β) 0 ≤ Fintype.card ι - A.card :=
      Finset.card_compl A ▸ Finset.card_le_card hsub
    have := Finset.card_le_univ A
    omega
  by_contra hne
  exact not_le_of_gt hwt (le_hammingDist_zero_of_le_minDist hmin hdiff_mem (sub_ne_zero.mpr hne))

/-- Coordinate-wise root bound: if `u` and `v` disagree at coordinate `i`, then `curveEval u β i =
curveEval v β i` holds for at most `r` values of `β ∈ A'`. -/
theorem card_agree_at_disagree_coord_le {F ι : Type*} [Field F] [DecidableEq F]
    {r : ℕ} (u v : Fin (r + 1) → ι → F) (i : ι) (hne : ∃ j, u j i ≠ v j i) (A' : Finset F) :
    (A'.filter (fun β => curveEval u β i = curveEval v β i)).card ≤ r := by
  set P : Polynomial F :=
    ∑ j : Fin (r + 1), Polynomial.C (u j i - v j i) * Polynomial.X ^ (j : ℕ)
  have hPne : P ≠ 0 := by
    rcases hne with ⟨j, hj⟩
    intro hP0
    have hc := congr_arg (fun q : Polynomial F => q.coeff (j : ℕ)) hP0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Polynomial.coeff_zero, sub_eq_zero] at hc
    exact hj hc
  have hdeg : P.natDegree ≤ r :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp j.isLt)
  refine (Polynomial.card_le_natDegree_of_forall_eval_eq_zero hPne fun β hβ => ?_).trans hdeg
  have hev : P.eval β = curveEval u β i - curveEval v β i := by
    simp only [P, curveEval, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hev, (Finset.mem_filter.mp hβ).2, sub_self]

/-- Weighted double-counting step on a collinear subset `A'`: if `A'.card > r * (B * n - A_thr + 1)`
and `curveEval v β` agrees with `curveEval u β` with weight `≥ A_thr` for all `β ∈ A'`, then
`IsCorrAgreeWt C w A_thr u v`. -/
theorem corrAgreeWt_of_collinear_subset {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {C : Submodule F (ι → F)} {r B A_thr : ℕ}
    (w : ι → ℕ) (hw : ∀ i, w i ≤ B)
    (u v : Fin (r + 1) → ι → F) (hv : ∀ j, v j ∈ C)
    (A' : Finset F) (hK : r * (B * Fintype.card ι - A_thr + 1) < A'.card)
    (hagree : ∀ β ∈ A', A_thr ≤ wtAgree w (curveEval u β) (curveEval v β)) :
    IsCorrAgreeWt C w A_thr u v := by
  classical
  refine ⟨hv, ?_⟩
  set D' := Finset.univ.filter (fun i : ι => ∀ j, u j i = v j i)
  set S_agr := ∑ i ∈ D', w i
  by_contra hlt
  have hS_lt : S_agr < A_thr := by convert not_le.mp hlt
  have hW_le : ∑ i : ι, w i ≤ B * Fintype.card ι :=
    (Finset.sum_le_sum fun i _ => hw i).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm])
  have hAB : A_thr ≤ B * Fintype.card ι := by
    obtain ⟨β, hβ⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
    exact (hagree β hβ).trans
      ((Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hW_le)
  have hdouble : A'.card * A_thr ≤ A'.card * S_agr + r * ∑ i ∈ D'ᶜ, w i := calc
    A'.card * A_thr ≤ ∑ β ∈ A', wtAgree w (curveEval u β) (curveEval v β) :=
        (by rw [Finset.sum_const, smul_eq_mul] : A'.card * A_thr = ∑ _β ∈ A', A_thr).trans_le
          (Finset.sum_le_sum hagree)
    _ = ∑ i : ι, w i * (A'.filter fun β => curveEval u β i = curveEval v β i).card := by
        simp only [wtAgree, Finset.sum_filter]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ (∑ i ∈ D', w i * A'.card) + (∑ i ∈ D'ᶜ, w i * r) := by
        rw [← Finset.sum_add_sum_compl D']
        exact add_le_add
          (Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
          (Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ <|
            card_agree_at_disagree_coord_le u v i (by
              simpa only [D', Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
                not_forall] using hi) A')
    _ = A'.card * S_agr + r * ∑ i ∈ D'ᶜ, w i := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, mul_comm _ A'.card, mul_comm _ r]
  rw [← Finset.sum_add_sum_compl D' w] at hW_le
  set Δ := A_thr - S_agr
  set M := B * Fintype.card ι - A_thr
  have hΔ : 1 ≤ Δ := by omega
  have hle1 : r * M ≤ r * M * Δ := Nat.le_mul_of_pos_right _ (by omega)
  have hA : A_thr = S_agr + Δ := by omega
  have hC : ∑ i ∈ D'ᶜ, w i ≤ M + Δ := by omega
  nlinarith

/-- Specialization of unit-weight correlated agreement (`w ≡ 1`, `A_thr = |ι| - e`) to
`IsCorrAgree`. -/
theorem isCorrAgree_of_wt_one {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ] [DecidableEq F]
    {C : Submodule F (ι → F)} {e : ℕ} (he : e ≤ Fintype.card ι)
    {u v : κ → ι → F} (hv : IsCorrAgreeWt C (fun _ => 1) (Fintype.card ι - e) u v) :
    IsCorrAgree C e u v := by
  refine ⟨hv.1, ?_⟩
  have hv2 := hv.2
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hv2
  have := card_disagree_add_agree u v
  omega

end Cslib.Code.LinearCodeIOPP
