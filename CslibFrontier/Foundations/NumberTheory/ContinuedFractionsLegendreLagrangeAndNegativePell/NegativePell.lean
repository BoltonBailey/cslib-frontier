/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Defs
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.DiophantineApprox
import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Internal
import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.RationalCF
import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.SqrtCF
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fundamental Positive Pell, Complete Negative Pell `iff`, and the `D = 34` Hasse Counterexample

Strictly zero-`Real`, zero-`Complex` formalization of the constructive fundamental positive Pell
solution, the complete negative Pell equivalence `x² - D y² = -1 ↔ Odd (sqrtCFPeriod D)`,
Legendre's `p ≡ 1 (mod 4)` theorem, `q ≡ 3 (mod 4)` modular obstruction, and the `D = 34` integral
Hasse-principle counterexample.

## Main results

* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_sqrtCF_fundamental_pell`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.negative_pell_solvable_iff_odd_period`
* `negative_pell_prime_one_mod_four_and_hasse_thirty_four`

## References

* J.-L. Lagrange, Miscellanea Taurinensia 4 (1766–1769, pub. 1773; Œuvres I, 671–731).
* A.-M. Legendre, Hist. Acad. Roy. Sci. Paris 1785 (pub. 1788), 465–559.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.ContinuedFractionsAndNegPell

open Internal

private def sqrtCFTailList (D : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, j => sqrtCFQuot D j :: sqrtCFTailList D n (j + 1)

private theorem sqrtCFTailList_props {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ (n j : ℕ), 1 ≤ j →
      (sqrtCFTailList D n j).length = n ∧
      (∀ a ∈ sqrtCFTailList D n j, 1 ≤ a) ∧
      (∀ h : sqrtCFTailList D (n + 1) j ≠ [],
        (sqrtCFTailList D (n + 1) j).getLast h = sqrtCFQuot D (j + n)) ∧
      ∀ k : ℕ, k ≤ n →
        (sqrtCFTailList D n j).drop k = sqrtCFTailList D (n - k) (j + k)
  | 0, j, _ =>
      ⟨rfl, fun _ hx => False.elim (List.not_mem_nil hx), fun _ => rfl, fun k hk => by
        obtain rfl : k = 0 := by omega
        rfl⟩
  | n' + 1, j, hj1 => by
      obtain ⟨hlen, hpos, hlast, hdrop⟩ := sqrtCFTailList_props hD n' (j + 1) (by omega)
      have ha_ge1 : 1 ≤ sqrtCFQuot D j := (sqrtCFState_step_spec hD hj1).left
      refine ⟨by simp only [sqrtCFTailList, List.length_cons, hlen], fun a ha => ?_, fun _ => ?_,
        fun k hk => ?_⟩
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact ha_ge1
        · exact hpos a ha'
      · have hne' : sqrtCFTailList D (n' + 1) (j + 1) ≠ [] := List.cons_ne_nil _ _
        change (sqrtCFQuot D j :: sqrtCFTailList D (n' + 1) (j + 1)).getLast _ = _
        rw [List.getLast_cons hne', hlast hne', show j + 1 + n' = j + (n' + 1) by omega]
      · cases k with
        | zero => simp only [List.drop_zero, Nat.sub_zero, add_zero]
        | succ k' =>
            change (sqrtCFTailList D n' (j + 1)).drop k' = _
            rw [hdrop k' (by omega), show n' + 1 - (k' + 1) = n' - k' by omega,
              show j + (k' + 1) = j + 1 + k' by omega]

private theorem cfConvState_sqrtCFTailList {D : ℕ} (hD : ¬ IsSquare D) (N : ℕ) :
    ∀ k : ℕ, k ≤ N →
      cfConvState (Nat.sqrt D : ℤ) (sqrtCFTailList D N 1) k = sqrtCFConvState D k
  | 0, _ => rfl
  | k' + 1, hk1 => by
      have ih' := cfConvState_sqrtCFTailList hD N k' (by omega)
      obtain ⟨_, _, _, hdrop⟩ := sqrtCFTailList_props hD N 1 le_rfl
      have hd := hdrop k' (by omega)
      rw [show N - k' = (N - k' - 1) + 1 by omega, show 1 + k' = k' + 1 by omega] at hd
      simp only [cfConvState, hd, sqrtCFTailList, ih', sqrtCFConvState]

private theorem sqrtCFConv_pos_and_mono {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ k : ℕ,
      1 ≤ sqrtCFConvNum D k ∧
      1 ≤ sqrtCFConvDen D k ∧
      0 ≤ (sqrtCFConvState D k).fst.fst ∧
      sqrtCFConvNum D k ≤ sqrtCFConvNum D (k + 1) ∧
      sqrtCFConvDen D k ≤ sqrtCFConvDen D (k + 1) := by
  obtain ⟨_, hs_pos, _, _⟩ := nonsquare_bounds hD
  have hq_ge1 : ∀ j : ℕ, 1 ≤ j → 1 ≤ sqrtCFQuot D j := fun j hj =>
    (sqrtCFState_step_spec hD hj).left
  intro k
  induction k with
  | zero =>
      have ha1 := hq_ge1 1 le_rfl
      dsimp only [sqrtCFConvNum, sqrtCFConvDen, sqrtCFConvState]
      refine ⟨by omega, le_rfl, zero_le_one, by nlinarith, ?_⟩
      simpa only [mul_one, add_zero] using ha1
  | succ k' ih =>
      obtain ⟨hp_pos, hq_pos, _, hp_le, hq_le⟩ := ih
      have ha2 := hq_ge1 (k' + 2) (by omega)
      have hp1_pos : 1 ≤ sqrtCFConvNum D (k' + 1) := hp_pos.trans hp_le
      have hq1_pos : 1 ≤ sqrtCFConvDen D (k' + 1) := hq_pos.trans hq_le
      refine ⟨hp1_pos, hq1_pos, by change 0 ≤ sqrtCFConvNum D k'; linarith, ?_, ?_⟩
      · change sqrtCFConvNum D (k' + 1) ≤
          (sqrtCFQuot D (k' + 2) : ℤ) * sqrtCFConvNum D (k' + 1) + sqrtCFConvNum D k'
        nlinarith
      · change sqrtCFConvDen D (k' + 1) ≤
          sqrtCFQuot D (k' + 2) * sqrtCFConvDen D (k' + 1) + sqrtCFConvDen D k'
        have hm := Nat.mul_le_mul_right (sqrtCFConvDen D (k' + 1)) ha2
        omega

private theorem sqrtCFConv_mono_le {D : ℕ} (hD : ¬ IsSquare D) {i j : ℕ} (hij : i ≤ j) :
    sqrtCFConvNum D i ≤ sqrtCFConvNum D j ∧ sqrtCFConvDen D i ≤ sqrtCFConvDen D j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp only [add_zero, le_rfl, and_self]
  | succ d' ih =>
      obtain ⟨hp, hq⟩ := ih (by omega)
      obtain ⟨_, _, _, hp_step, hq_step⟩ := sqrtCFConv_pos_and_mono hD (i + d')
      rw [show i + (d' + 1) = (i + d') + 1 by omega]
      exact ⟨hp.trans hp_step, hq.trans hq_step⟩

private theorem pell_unit_is_sqrtCF_convergent {D : ℕ} (hD : ¬ IsSquare D)
    {x y : ℕ} {ε : ℤ} (hy : 1 ≤ y) (hε : ε = 1 ∨ ε = -1)
    (hsol : (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = ε) :
    ∃ k : ℕ,
      sqrtCFConvNum D k = (x : ℤ) ∧
      sqrtCFConvDen D k = y ∧
      sqrtCFPeriod D ∣ k + 1 ∧
      (-1 : ℤ) ^ (k + 1) = ε := by
  obtain ⟨hD_ge2, hs_pos, _, hD_upper⟩ := nonsquare_bounds hD
  obtain ⟨hℓ_ge1, _, _, _, _, hret_iff, _, _, hnorm, _, _⟩ :=
    lagrange_sqrtCF_periodic_palindrome_and_norm hD
  set s := Nat.sqrt D
  set ℓ := sqrtCFPeriod D
  have hx_ge_y : y ≤ x := by
    have hx2 : (y : ℤ) ^ 2 ≤ (x : ℤ) ^ 2 := by rcases hε with rfl | rfl <;> nlinarith
    exact_mod_cast (by nlinarith : (y : ℤ) ≤ (x : ℤ))
  have hcop_xy : Int.gcd (x : ℤ) y = 1 := gcd_eq_one_of_bezout_unit <| by
    rw [show (x : ℤ) * (x : ℤ) - (D : ℤ) * (y : ℤ) * (y : ℤ) = ε by linear_combination hsol]
    rcases hε with rfl | rfl <;> rfl
  let m : ℕ := 2 * s * y + 2
  let N : ℕ := 2 * m * ℓ
  have hN_ge : 4 * s * y + 4 ≤ N := by
    have := Nat.mul_le_mul_left (2 * m) hℓ_ge1
    dsimp only [m, N] at this ⊢
    nlinarith
  let as : List ℕ := sqrtCFTailList D N 1
  obtain ⟨hlen_N, hpos_N, _, _⟩ := sqrtCFTailList_props hD N 1 le_rfl
  obtain ⟨_, _, hlast_as, _⟩ := sqrtCFTailList_props hD (N - 1) 1 le_rfl
  have hstate_N : sqrtCFState D N = (s, 1) := by
    have hsnd1 : (sqrtCFState D N).snd = 1 := (hret_iff N).mpr ⟨2 * m, mul_comm _ _⟩
    obtain ⟨_, _, hle, _, hgt, _, _, _⟩ :=
      isReduced_bounds hD (sqrtCFState_isReduced hD N (by omega))
    exact Prod.ext (by omega) hsnd1
  have hcan_as : IsCanonicalCFTail as := by
    refine ⟨hpos_N, fun hne => ?_⟩
    have hl := hlast_as (by simpa only [show N - 1 + 1 = N by omega] using hne)
    simp only [show N - 1 + 1 = N by omega, show 1 + (N - 1) = N by omega] at hl
    change as.getLast hne ≥ 2
    rw [show as.getLast hne = sqrtCFQuot D N from hl]
    simp only [sqrtCFQuot, hstate_N, Nat.div_one]
    omega
  let r : ℚ := evalCF (s : ℤ) as
  have hcf_r : ratCF r = ((s : ℤ), as) :=
    ((existsUnique_canonical_ratCF r).right.right.unique ⟨hcan_as, rfl⟩
      ⟨(existsUnique_canonical_ratCF r).left, (existsUnique_canonical_ratCF r).right.left⟩).symm
  obtain ⟨hnumL, hdenL, hmain_r, _, _⟩ := cfConv_det_coprime_sandwich_and_fib r
  have hconv_eq : ∀ k ≤ N,
      cfConvNum (s : ℤ) as k = sqrtCFConvNum D k ∧
      cfConvDen (s : ℤ) as k = sqrtCFConvDen D k := fun k hk => by
    simp only [cfConvNum, cfConvDen, sqrtCFConvNum, sqrtCFConvDen, as, s,
      cfConvState_sqrtCFTailList hD N k hk, and_self]
  set pN : ℤ := sqrtCFConvNum D N
  set qN : ℕ := sqrtCFConvDen D N
  have hL_r : (ratCF r).snd.length = N := by
    rw [hcf_r]
    exact hlen_N
  have hqN_ge : 4 * s * y + 4 ≤ qN := by
    have hfib := (hmain_r N (by rw [hL_r])).right.left
    simp only [hcf_r] at hfib
    rw [(hconv_eq N le_rfl).right] at hfib
    exact (hN_ge.trans (fib_succ_ge_self N)).trans hfib
  have hr_eq : r = (pN : ℚ) / (qN : ℚ) := by
    rw [← Rat.num_div_den r, ← hnumL, ← hdenL, hL_r, hcf_r]
    dsimp only
    rw [(hconv_eq N le_rfl).left, (hconv_eq N le_rfl).right]
  have hpN_pos : 1 ≤ pN := (sqrtCFConv_pos_and_mono hD N).left
  have hpN_norm : pN ^ 2 - (D : ℤ) * (qN : ℤ) ^ 2 = -((D - s ^ 2 : ℕ) : ℤ) := by
    have hQ_N1 : (sqrtCFState D (N + 1)).snd = D - s ^ 2 := by
      rw [sqrtCFState, hstate_N]
      simp only [quadCFStep, Nat.div_one, mul_one, show s + s - s = s by omega, s]
    have hodd_N1 : Odd (N + 1) := ⟨m * ℓ, by
      dsimp only [N]
      ring⟩
    rw [hnorm N, hQ_N1, hodd_N1.neg_one_pow, neg_one_mul]
  have hQ1_le : ((D - s ^ 2 : ℕ) : ℤ) ≤ 2 * (s : ℤ) := by
    exact_mod_cast (show D - s ^ 2 ≤ 2 * s by omega)
  have hclose_z : 2 * (y : ℤ) * |pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| < (qN : ℤ) := by
    set S : ℤ := pN * (y : ℤ) + (x : ℤ) * (qN : ℤ)
    have hqN_z : 4 * (s : ℤ) * (y : ℤ) + 4 ≤ (qN : ℤ) := by exact_mod_cast hqN_ge
    have hS_pos : 0 < S := by nlinarith only [hpN_pos, hy, hx_ge_y, hqN_z, hs_pos]
    have h4q_lt_3p : 4 * (qN : ℤ) < 3 * pN := by
      have hqN_4s : 4 * (s : ℤ) + 4 ≤ (qN : ℤ) := by nlinarith only [hqN_z, hs_pos, hy]
      have h9 : (4 * (qN : ℤ)) ^ 2 < 9 * pN ^ 2 := by
        nlinarith only [hpN_norm, hD_ge2, hqN_4s, hs_pos, hQ1_le]
      nlinarith only [h9, hpN_pos]
    have h3_rhs : 7 * (y : ℤ) * (qN : ℤ) ^ 2 < 3 * (qN : ℤ) * S := by
      have hqN_pos_z : 0 < (qN : ℤ) := by nlinarith only [hy, hs_pos, hqN_z]
      have hlin : 7 * (y : ℤ) * (qN : ℤ) < 3 * S := by
        dsimp only [S]
        nlinarith only [h4q_lt_3p, hy, hx_ge_y, hqN_pos_z]
      nlinarith only [hlin, hqN_pos_z]
    have hdiff_sq : (pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)) * S =
        -((D - s ^ 2 : ℕ) : ℤ) * (y : ℤ) ^ 2 - ε * (qN : ℤ) ^ 2 := by
      dsimp only [S]
      linear_combination (y : ℤ) ^ 2 * hpN_norm - (qN : ℤ) ^ 2 * hsol
    have habs_prod : |pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| * S ≤
        (qN : ℤ) ^ 2 + 2 * (s : ℤ) * (y : ℤ) ^ 2 := by
      rw [← abs_of_pos hS_pos, ← abs_mul, hdiff_sq, abs_le]
      have hQ1_nn : (0 : ℤ) ≤ ((D - s ^ 2 : ℕ) : ℤ) := Nat.cast_nonneg _
      rcases hε with rfl | rfl <;>
        exact ⟨by nlinarith only [hQ1_le, hQ1_nn, hy, hs_pos],
          by nlinarith only [hQ1_le, hQ1_nn, hy, hs_pos]⟩
    have h12_lt : 12 * (s : ℤ) * (y : ℤ) ^ 2 < (qN : ℤ) ^ 2 := by
      have hsy_nn : (0 : ℤ) ≤ (s : ℤ) * (y : ℤ) := by nlinarith only [hs_pos, hy]
      have hs2 : (s : ℤ) * (y : ℤ) ^ 2 ≤ ((s : ℤ) * (y : ℤ)) ^ 2 := by
        nlinarith only [hs_pos, sq_nonneg (y : ℤ)]
      nlinarith only [hqN_z, hsy_nn, hs2]
    have h6_lhs : 6 * (y : ℤ) * (|pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| * S) <
        7 * (y : ℤ) * (qN : ℤ) ^ 2 := by
      have hprod_lt : 6 * (|pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| * S) < 7 * (qN : ℤ) ^ 2 := by
        linarith only [habs_prod, h12_lt]
      nlinarith only [hprod_lt, hy]
    nlinarith only [h6_lhs, h3_rhs, hS_pos]
  have hlt_leg : |r - (x : ℚ) / (y : ℚ)| < (2 * (y : ℚ) ^ 2)⁻¹ := by
    have hy_pos : (0 : ℚ) < (y : ℚ) := by cast_linarith
    have hqN_pos : (0 : ℚ) < (qN : ℚ) := by cast_linarith [show 1 ≤ qN by omega]
    have hdiff_q : r - (x : ℚ) / (y : ℚ) =
        ((pN * (y : ℤ) - (x : ℤ) * (qN : ℤ) : ℤ) : ℚ) / ((qN : ℚ) * (y : ℚ)) := by
      rw [hr_eq]
      push_cast
      field_simp [hy_pos.ne', hqN_pos.ne']
    rw [hdiff_q, abs_div, abs_of_pos (mul_pos hqN_pos hy_pos), ← Int.cast_abs, ← one_div,
      div_lt_div_iff₀ (mul_pos hqN_pos hy_pos) (by positivity)]
    have hclose_q : 2 * (y : ℚ) * ((|pN * (y : ℤ) - (x : ℤ) * (qN : ℤ)| : ℤ) : ℚ) < (qN : ℚ) := by
      exact_mod_cast hclose_z
    nlinarith only [hclose_q, hy_pos]
  obtain ⟨k, hk_le, hpk, hqk⟩ :=
    legendre_convergent_of_lt_inv_two_sq_and_sharp.left r (x : ℤ) y hy hcop_xy hlt_leg
  have hk_N : k ≤ N := by rwa [hL_r] at hk_le
  simp only [hcf_r] at hpk hqk
  rw [(hconv_eq k hk_N).left] at hpk
  rw [(hconv_eq k hk_N).right] at hqk
  have hnorm_k : (-1 : ℤ) ^ (k + 1) * ((sqrtCFState D (k + 1)).snd : ℤ) = ε := by
    have hn := hnorm k
    rw [hpk, hqk] at hn
    exact hn.symm.trans hsol
  have hQ_eq1 : (sqrtCFState D (k + 1)).snd = 1 := by
    have habs := congrArg Int.natAbs hnorm_k
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast] at habs
    rcases hε with rfl | rfl <;> exact habs
  have hdvd_k1 : ℓ ∣ k + 1 := (hret_iff (k + 1)).mp hQ_eq1
  rw [hQ_eq1, Nat.cast_one, mul_one] at hnorm_k
  exact ⟨k, hpk, hqk, hdvd_k1, hnorm_k⟩

/-- Constructive fundamental positive Pell theorem: with `k₀ = ℓ - 1` when `Even ℓ` and
`k₀ = 2 * ℓ - 1` when `Odd ℓ`, `(p_{k₀}, q_{k₀})` is the unique least positive solution of
`x² - D y² = 1`. -/
theorem lagrange_sqrtCF_fundamental_pell {D : ℕ} (hD : ¬ IsSquare D) :
    let ℓ := sqrtCFPeriod D
    let k₀ := if Even ℓ then ℓ - 1 else 2 * ℓ - 1
    let x₁ := (sqrtCFConvNum D k₀).natAbs
    let y₁ := sqrtCFConvDen D k₀
    1 ≤ x₁ ∧ 1 ≤ y₁ ∧
    (x₁ : ℤ) ^ 2 - (D : ℤ) * (y₁ : ℤ) ^ 2 = 1 ∧
    ∀ x y : ℕ, 1 ≤ y → (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = 1 →
      x₁ ≤ x ∧ y₁ ≤ y := by
  obtain ⟨hℓ_ge1, _, _, _, _, _, _, _, _, hnorm_1, hnorm_2⟩ :=
    lagrange_sqrtCF_periodic_palindrome_and_norm hD
  dsimp only
  set ℓ := sqrtCFPeriod D
  set k₀ := if Even ℓ then ℓ - 1 else 2 * ℓ - 1
  obtain ⟨hp_pos, hq_pos, _, _, _⟩ := sqrtCFConv_pos_and_mono hD k₀
  have hx1_cast : ((sqrtCFConvNum D k₀).natAbs : ℤ) = sqrtCFConvNum D k₀ :=
    Int.natAbs_of_nonneg (by linarith)
  have hsol_k0 : ((sqrtCFConvNum D k₀).natAbs : ℤ) ^ 2 -
      (D : ℤ) * (sqrtCFConvDen D k₀ : ℤ) ^ 2 = 1 := by
    rw [hx1_cast]
    dsimp only [k₀]
    split_ifs with hev
    · rw [hnorm_1, hev.neg_one_pow]
    · exact hnorm_2
  refine ⟨by omega, hq_pos, hsol_k0, fun x y hy hsol => ?_⟩
  obtain ⟨k, hpk, hqk, ⟨q, hq_mul⟩, hpow1⟩ :=
    pell_unit_is_sqrtCF_convergent hD hy (Or.inl rfl) hsol
  change k + 1 = ℓ * q at hq_mul
  have hq_ge1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hq_mul
    omega
  have hk0_le_k : k₀ ≤ k := by
    dsimp only [k₀]
    split_ifs with hev
    · have := Nat.mul_le_mul_left ℓ hq_ge1
      rw [mul_one] at this
      omega
    · have hev_k1 : Even (k + 1) := by
        by_contra hno
        rw [(Nat.not_even_iff_odd.mp hno).neg_one_pow] at hpow1
        omega
      have hev_q : Even q := by
        by_contra hno
        exact (Nat.not_even_iff_odd.mpr
          ((Nat.not_even_iff_odd.mp hev).mul (Nat.not_even_iff_odd.mp hno)))
          (hq_mul ▸ hev_k1)
      obtain ⟨r, rfl⟩ := hev_q
      have := Nat.mul_le_mul_left ℓ (show 2 ≤ r + r by omega)
      omega
  obtain ⟨hp_le, hq_le⟩ := sqrtCFConv_mono_le hD hk0_le_k
  rw [← hx1_cast, hpk] at hp_le
  rw [hqk] at hq_le
  exact ⟨by exact_mod_cast hp_le, hq_le⟩

/-- Complete negative Pell theorem (`iff`): for every non-square `D : ℕ`, `x² - D y² = -1` is
solvable in `ℕ` (equivalently `ℤ`) iff `Odd (sqrtCFPeriod D)`, and when `Odd (sqrtCFPeriod D)`,
`((sqrtCFConvNum D (ℓ - 1)).natAbs, sqrtCFConvDen D (ℓ - 1))` is the unique least positive
solution. -/
theorem negative_pell_solvable_iff_odd_period {D : ℕ} (hD : ¬ IsSquare D) :
    ((∃ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1) ↔ Odd (sqrtCFPeriod D)) ∧
    (Odd (sqrtCFPeriod D) →
      let x₀ := (sqrtCFConvNum D (sqrtCFPeriod D - 1)).natAbs
      let y₀ := sqrtCFConvDen D (sqrtCFPeriod D - 1)
      1 ≤ x₀ ∧ 1 ≤ y₀ ∧
      (x₀ : ℤ) ^ 2 - (D : ℤ) * (y₀ : ℤ) ^ 2 = -1 ∧
      ∀ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1 → x₀ ≤ x ∧ y₀ ≤ y) := by
  obtain ⟨hℓ_ge1, _, _, _, _, _, _, _, _, hnorm_1, _⟩ :=
    lagrange_sqrtCF_periodic_palindrome_and_norm hD
  set ℓ := sqrtCFPeriod D
  have hy_ge1_of_neg : ∀ {x y : ℕ}, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1 → 1 ≤ y := by
    intro x y hsol
    by_contra hy0
    have h0 : y = 0 := by omega
    subst h0
    push_cast at hsol
    linarith [sq_nonneg (x : ℤ)]
  have hodd_part : Odd ℓ →
      let x₀ := (sqrtCFConvNum D (ℓ - 1)).natAbs
      let y₀ := sqrtCFConvDen D (ℓ - 1)
      1 ≤ x₀ ∧ 1 ≤ y₀ ∧
      (x₀ : ℤ) ^ 2 - (D : ℤ) * (y₀ : ℤ) ^ 2 = -1 ∧
      ∀ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1 → x₀ ≤ x ∧ y₀ ≤ y := fun hodd => by
    dsimp only
    obtain ⟨hp_pos, hq_pos, _, _, _⟩ := sqrtCFConv_pos_and_mono hD (ℓ - 1)
    have hx0_cast : ((sqrtCFConvNum D (ℓ - 1)).natAbs : ℤ) = sqrtCFConvNum D (ℓ - 1) :=
      Int.natAbs_of_nonneg (by linarith)
    have hsol0 : ((sqrtCFConvNum D (ℓ - 1)).natAbs : ℤ) ^ 2 -
        (D : ℤ) * (sqrtCFConvDen D (ℓ - 1) : ℤ) ^ 2 = -1 := by
      rw [hx0_cast, hnorm_1, hodd.neg_one_pow]
    refine ⟨by omega, hq_pos, hsol0, fun x y hsol => ?_⟩
    obtain ⟨k, hpk, hqk, ⟨q, hq_mul⟩, _⟩ :=
      pell_unit_is_sqrtCF_convergent hD (hy_ge1_of_neg hsol) (Or.inr rfl) hsol
    change k + 1 = ℓ * q at hq_mul
    have hq_ge1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hq_mul
      omega
    have hk_ge : ℓ - 1 ≤ k := by
      have := Nat.mul_le_mul_left ℓ hq_ge1
      rw [mul_one] at this
      omega
    obtain ⟨hp_le, hq_le⟩ := sqrtCFConv_mono_le hD hk_ge
    rw [← hx0_cast, hpk] at hp_le
    rw [hqk] at hq_le
    exact ⟨by exact_mod_cast hp_le, hq_le⟩
  refine ⟨⟨?_, fun hodd => ?_⟩, hodd_part⟩
  · rintro ⟨x, y, hsol⟩
    obtain ⟨k, _, _, ⟨q, hq_mul⟩, hpow⟩ :=
      pell_unit_is_sqrtCF_convergent hD (hy_ge1_of_neg hsol) (Or.inr rfl) hsol
    have hodd_k1 : Odd (k + 1) := by
      by_contra hno
      rw [(Nat.not_odd_iff_even.mp hno).neg_one_pow] at hpow
      omega
    rw [hq_mul] at hodd_k1
    by_contra hno_ℓ
    exact (Nat.not_even_iff_odd.mpr hodd_k1) ((Nat.not_odd_iff_even.mp hno_ℓ).mul_right q)
  · obtain ⟨_, _, hsol0, _⟩ := hodd_part hodd
    exact ⟨(sqrtCFConvNum D (ℓ - 1)).natAbs, sqrtCFConvDen D (ℓ - 1), hsol0⟩

private theorem hensel_five_pow_sq_add_one :
    ∀ e : ℕ, ∃ x : ℤ, (5 : ℤ) ∣ x - 2 ∧ ((5 : ℤ) ^ e) ∣ x ^ 2 + 1
  | 0 => ⟨2, ⟨0, by ring⟩, one_dvd _⟩
  | 1 => ⟨2, ⟨0, by ring⟩, ⟨1, by ring⟩⟩
  | e + 2 => by
      obtain ⟨x, ⟨k, hk⟩, ⟨t, ht⟩⟩ := hensel_five_pow_sq_add_one (e + 1)
      refine ⟨x + (5 : ℤ) ^ (e + 1) * t,
        ⟨k + (5 : ℤ) ^ e * t, by rw [pow_succ']; linear_combination hk⟩,
        ⟨t * (2 * k + 1) + (5 : ℤ) ^ e * t ^ 2, ?_⟩⟩
      have hx_eq : x = 5 * k + 2 := by linear_combination hk
      calc (x + (5 : ℤ) ^ (e + 1) * t) ^ 2 + 1
          = (x ^ 2 + 1) + 2 * x * (5 : ℤ) ^ (e + 1) * t +
              ((5 : ℤ) ^ (e + 1)) ^ 2 * t ^ 2 := by ring
        _ = (5 : ℤ) ^ (e + 2) * (t * (2 * k + 1) + (5 : ℤ) ^ e * t ^ 2) := by
            rw [ht, hx_eq, pow_succ, pow_succ]
            ring

private theorem sqrtCFPeriod_thirty_four : sqrtCFPeriod 34 = 4 := by
  have hs34 : Nat.sqrt 34 = 5 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by decide))) (Nat.le_sqrt.mpr (by decide))
  dsimp only [sqrtCFPeriod]
  rw [show (2 * 34 : ℕ) = 64 + 1 + 1 + 1 + 1 from rfl]
  simp only [sqrtCFPeriodLoop, quadCFStep, hs34]
  decide

/-- A.-M. Legendre's (1785) prime `p ≡ 1 (mod 4)` negative Pell theorem, `q ≡ 3 (mod 4)` modular
obstruction, and the `D = 34` integral Hasse-principle counterexample:
(1) for every prime `p ≡ 1 (mod 4)`, `Odd (sqrtCFPeriod p)` and `x² - p y² = -1` has an integer
solution;
(2) if any prime `q ≡ 3 (mod 4)` divides `D`, `Even (sqrtCFPeriod D)` and `x² - D y² = -1` has no
integer solution;
(3) for `D = 34 = 2 * 17`, `sqrtCFPeriod 34 = 4` (even), so `x² - 34 y² = -1` has NO solution in
`ℤ`, despite having a rational solution `(3 / 5, 1 / 5)` and an integer congruence solution modulo
EVERY `m : ℕ` (`1 ≤ m`)! -/
theorem negative_pell_prime_one_mod_four_and_hasse_thirty_four :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      Odd (sqrtCFPeriod p) ∧ ∃ x y : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = -1) ∧
    (∀ D q : ℕ, ¬ IsSquare D → q.Prime → q % 4 = 3 → q ∣ D →
      Even (sqrtCFPeriod D) ∧ ¬ ∃ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1) ∧
    sqrtCFPeriod 34 = 4 ∧
    (¬ ∃ x y : ℤ, x ^ 2 - 34 * y ^ 2 = -1) ∧
    ((3 / 5 : ℚ) ^ 2 - 34 * (1 / 5 : ℚ) ^ 2 = -1) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ x y : ℤ, (m : ℤ) ∣ x ^ 2 - 34 * y ^ 2 + 1 := by
  refine ⟨?_, ?_, sqrtCFPeriod_thirty_four, ?_, by norm_num, ?_⟩
  · intro p hp hp4
    have hp_nsq : ¬ IsSquare p := hp.not_isSquare
    obtain ⟨_, hy1_ge1, hsol1, hmin1⟩ := lagrange_sqrtCF_fundamental_pell hp_nsq
    set k₀ := if Even (sqrtCFPeriod p) then sqrtCFPeriod p - 1 else 2 * sqrtCFPeriod p - 1
    set x₁ := (sqrtCFConvNum p k₀).natAbs
    set y₁ := sqrtCFConvDen p k₀
    have hnat_eq : x₁ ^ 2 = p * y₁ ^ 2 + 1 := by
      zify
      linarith
    have hpar4 : y₁ % 2 = 0 ∧ x₁ % 2 = 1 := by
      have h4 : (x₁ % 4) ^ 2 % 4 = ((y₁ % 4) ^ 2 + 1) % 4 := by
        rw [← Nat.pow_mod, hnat_eq, Nat.add_mod, Nat.mul_mod, hp4, one_mul, Nat.mod_mod,
          Nat.pow_mod, ← Nat.add_mod]
      have hchk : ∀ a < 4, ∀ b < 4, a ^ 2 % 4 = (b ^ 2 + 1) % 4 →
          b % 2 = 0 ∧ a % 2 = 1 := by decide
      have ⟨hb, ha⟩ := hchk (x₁ % 4) (Nat.mod_lt _ (by decide)) (y₁ % 4)
        (Nat.mod_lt _ (by decide)) h4
      exact ⟨by omega, by omega⟩
    obtain ⟨u, hyu⟩ : Even y₁ := Nat.even_iff.mpr hpar4.left
    obtain ⟨t, hxt⟩ : Odd x₁ := Nat.odd_iff.mpr hpar4.right
    have ht_ge1 : 1 ≤ t := by nlinarith [hp.two_le]
    have hprod : t * (t + 1) = p * u ^ 2 := by
      have h4 : (2 * t + 1) ^ 2 = p * (u + u) ^ 2 + 1 := by rw [← hxt, ← hyu, hnat_eq]
      nlinarith
    have hcop_t : Nat.Coprime t (t + 1) := by
      simp only [Nat.coprime_self_add_right, Nat.coprime_one_right_eq_true]
    have hsq_split : ∀ {a b : ℕ}, Nat.Coprime a b → a * b = u ^ 2 →
        ∃ v w : ℕ, a = v ^ 2 ∧ b = w ^ 2 := fun {a b} hcop hab => by
      obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr hcop) hab
      obtain ⟨w, hw⟩ :=
        exists_eq_pow_of_mul_eq_pow (isUnit_iff_eq_one.mpr hcop.symm) (mul_comm a b ▸ hab)
      exact ⟨v, w, hv, hw⟩
    have hex_neg : ∃ x y : ℕ, (x : ℤ) ^ 2 - (p : ℤ) * (y : ℤ) ^ 2 = -1 := by
      rcases hp.dvd_mul.mp ⟨u ^ 2, hprod⟩ with ⟨k, rfl⟩ | ⟨k, hk⟩
      · exfalso
        have hku : k * (p * k + 1) = u ^ 2 :=
          Nat.eq_of_mul_eq_mul_left hp.pos (by linear_combination hprod)
        obtain ⟨v, w, hk_sq, ht1_sq⟩ :=
          hsq_split (hcop_t.coprime_dvd_left ⟨p, mul_comm p k⟩) hku
        have hv_ge1 : 1 ≤ v := by nlinarith [Nat.pos_of_mul_pos_left ht_ge1]
        have hv_lt_u : v < u := by nlinarith [show 2 ≤ p * k + 1 by omega]
        have hwv : (w : ℤ) ^ 2 - (p : ℤ) * (v : ℤ) ^ 2 = 1 := by
          cast_linarith [show w ^ 2 = p * v ^ 2 + 1 by rw [← ht1_sq, hk_sq]]
        have := (hmin1 w v hv_ge1 hwv).right
        omega
      · have htk : t * k = u ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos
          (by rw [← mul_assoc, mul_comm p t, mul_assoc, ← hk, hprod])
        obtain ⟨v, w, ht_sq, hk_sq⟩ :=
          hsq_split (hcop_t.coprime_dvd_right ⟨p, hk.trans (mul_comm p k)⟩) htk
        exact ⟨v, w, by cast_linarith [show v ^ 2 + 1 = p * w ^ 2 by rw [← ht_sq, hk, hk_sq]]⟩
    exact ⟨(negative_pell_solvable_iff_odd_period hp_nsq).left.mp hex_neg, hex_neg⟩
  · intro D q hD hq hq4 hqD
    have hno_sol : ¬ ∃ x y : ℕ, (x : ℤ) ^ 2 - (D : ℤ) * (y : ℤ) ^ 2 = -1 := by
      rintro ⟨x, y, hsol⟩
      obtain ⟨d, rfl⟩ := hqD
      have : Fact q.Prime := ⟨hq⟩
      have hdvd_z : (q : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by
        rw [Nat.cast_mul] at hsol
        exact ⟨(d : ℤ) * (y : ℤ) ^ 2, by linear_combination hsol⟩
      have hz2 : (x : ZMod q) ^ 2 = -1 := by
        have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd_z
        push_cast at h0
        linear_combination h0
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨(x : ZMod q), by rw [← sq, hz2]⟩) hq4
    exact ⟨Nat.not_odd_iff_even.mp (mt (negative_pell_solvable_iff_odd_period hD).left.mpr hno_sol),
      hno_sol⟩
  · rintro ⟨x, y, hsol⟩
    have h34_nsq : ¬ IsSquare 34 := by
      rintro ⟨s, hs⟩
      have : s ≤ 6 := by nlinarith
      interval_cases s <;> omega
    have hodd34 : Odd (sqrtCFPeriod 34) :=
      (negative_pell_solvable_iff_odd_period h34_nsq).left.mp
        ⟨x.natAbs, y.natAbs, by simpa only [Int.natAbs_sq, Nat.cast_ofNat] using hsol⟩
    rw [sqrtCFPeriod_thirty_four] at hodd34
    rcases hodd34 with ⟨k, hk⟩
    omega
  · intro m hm1
    set e := m.factorization 5
    set m' := ordCompl[5] m
    have hm_eq : 5 ^ e * m' = m := Nat.ordProj_mul_ordCompl_eq_self m 5
    have hcop5 : Nat.Coprime 5 m' := Nat.coprime_ordCompl (by decide) (by omega)
    obtain ⟨xb, _, h5e⟩ := hensel_five_pow_sq_add_one e
    obtain ⟨u, v, hbez5⟩ : IsCoprime (5 : ℤ) m' := Int.isCoprime_iff_gcd_eq_one.mpr hcop5
    have hm'_dvd_a : (m' : ℤ) ∣ (3 * u) ^ 2 - 34 * u ^ 2 + 1 :=
      ⟨v * (2 - (m' : ℤ) * v), by linear_combination -(1 + 5 * u - (m' : ℤ) * v) * hbez5⟩
    let q5 : ℤ := (5 : ℤ) ^ e
    obtain ⟨α, β, hbez_crt⟩ : IsCoprime q5 (m' : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr <| by
      rw [show q5 = ((5 ^ e : ℕ) : ℤ) by simp only [q5, Nat.cast_pow, Nat.cast_ofNat],
        Int.gcd_natCast_natCast]
      exact hcop5.pow_left e
    let x : ℤ := 3 * u * (α * q5) + xb * (β * (m' : ℤ))
    let y : ℤ := u * (α * q5)
    have hcong : ∀ {d x₀ y₀ : ℤ}, d ∣ x - x₀ → d ∣ y - y₀ →
        d ∣ x₀ ^ 2 - 34 * y₀ ^ 2 + 1 → d ∣ x ^ 2 - 34 * y ^ 2 + 1 := fun {d x₀ y₀} hx hy h0 => by
      rw [show x ^ 2 - 34 * y ^ 2 + 1 = (x - x₀) * (x + x₀) - 34 * (y - y₀) * (y + y₀) +
        (x₀ ^ 2 - 34 * y₀ ^ 2 + 1) by ring]
      exact dvd_add (dvd_sub (hx.mul_right _) ((hy.mul_left 34).mul_right _)) h0
    have hdvd_q5 : q5 ∣ x ^ 2 - 34 * y ^ 2 + 1 := hcong (x₀ := xb) (y₀ := 0)
      ⟨α * (3 * u - xb), by
        dsimp only [x]
        linear_combination xb * hbez_crt⟩
      ⟨u * α, by
        dsimp only [y]
        ring⟩
      (by simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] using h5e)
    have hdvd_m' : (m' : ℤ) ∣ x ^ 2 - 34 * y ^ 2 + 1 := hcong (x₀ := 3 * u) (y₀ := u)
      ⟨β * (xb - 3 * u), by
        dsimp only [x]
        linear_combination 3 * u * hbez_crt⟩
      ⟨-u * β, by
        dsimp only [y]
        linear_combination u * hbez_crt⟩
      hm'_dvd_a
    exact ⟨x, y, by
      rw [← hm_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact IsCoprime.mul_dvd ⟨α, β, hbez_crt⟩ hdvd_q5 hdvd_m'⟩

end Cslib.NumberTheory.ContinuedFractionsAndNegPell
