/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Defs

import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Internal
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Periodic `√D` Continued Fractions, Central Palindrome, and Norm Identity

Strictly zero-`Real`, zero-`Complex` formalization of J.-L. Lagrange's (1770) periodic
Gauss–Lagrange continued-fraction expansion, central palindrome, and norm law for `√D`.

## Main results

* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_sqrtCF_periodic_palindrome_and_norm`

## References

* J.-L. Lagrange, Hist. Acad. Roy. Sci. Belles-Lettres Berlin 24 (1768, pub. 1770), 111–180.
* O. Perron, *Die Lehre von den Kettenbrüchen* (Teubner, 1913).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.ContinuedFractionsAndNegPell

open Internal

private theorem quadCFStep_inj_on_reduced {D P₁ Q₁ P₂ Q₂ : ℕ} (hD : ¬ IsSquare D)
    (hr₁ : IsReduced D P₁ Q₁) (hr₂ : IsReduced D P₂ Q₂)
    (heq :
      (let (_, P', Q') := quadCFStep D P₁ Q₁; (P', Q')) =
      (let (_, P', Q') := quadCFStep D P₂ Q₂; (P', Q'))) :
    (P₁, Q₁) = (P₂, Q₂) := by
  have hs₁ := quadCFStep_reduced hD hr₁
  have hs₂ := quadCFStep_reduced hD hr₂
  rcases hq₁ : quadCFStep D P₁ Q₁ with ⟨a₁, P₁', Q₁'⟩
  rcases hq₂ : quadCFStep D P₂ Q₂ with ⟨a₂, P₂', Q₂'⟩
  rw [hq₁] at hs₁ heq
  rw [hq₂] at hs₂ heq
  obtain ⟨_, _, hmul₁, hr₁', hrev₁⟩ := hs₁
  obtain ⟨_, _, hmul₂, _, hrev₂⟩ := hs₂
  have hp' : P₁' = P₂' := congrArg Prod.fst heq
  have hq' : Q₁' = Q₂' := congrArg Prod.snd heq
  obtain ⟨_, hQ'_pos, _, _, _, _, _, _⟩ := isReduced_bounds hD hr₁'
  have hQ_eq : Q₁ = Q₂ :=
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < Q₁') (by rw [hmul₁, hp', ← hmul₂, hq'])
  subst hQ_eq
  have hrev_eq : quadCFStep D P₁' Q₁ = quadCFStep D P₂' Q₁ := by rw [hp']
  rw [hrev₁, hrev₂] at hrev_eq
  have hrev_snd : (P₁, (D - P₁ ^ 2) / Q₁) = (P₂, (D - P₂ ^ 2) / Q₁) := congrArg Prod.snd hrev_eq
  have hP : P₁ = P₂ := congrArg Prod.fst hrev_snd
  exact Prod.ext hP rfl

private theorem sqrtCFState_inj_shift {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ (t a b : ℕ), 1 ≤ a → 1 ≤ b →
      sqrtCFState D (a + t) = sqrtCFState D (b + t) →
      sqrtCFState D a = sqrtCFState D b
  | 0, _, _, _, _, h => h
  | t + 1, a, b, ha, hb, h => by
      have hra := sqrtCFState_isReduced hD (a + t) (by omega)
      have hrb := sqrtCFState_isReduced hD (b + t) (by omega)
      have heq_ab : sqrtCFState D (a + t) = sqrtCFState D (b + t) := by
        have hstep : sqrtCFState D ((a + t) + 1) = sqrtCFState D ((b + t) + 1) := by
          simpa only [add_assoc] using h
        have hinj := quadCFStep_inj_on_reduced hD hra hrb hstep
        exact Prod.ext (congrArg Prod.fst hinj) (congrArg Prod.snd hinj)
      exact sqrtCFState_inj_shift hD t a b ha hb heq_ab

private theorem sqrtCFState_mul_snd {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ k : ℕ,
      (sqrtCFState D k).snd * (sqrtCFState D (k + 1)).snd = D - (sqrtCFState D (k + 1)).fst ^ 2
  | 0 => by
      rw [(sqrtCFState_one hD).left]
      simp only [sqrtCFState, one_mul]
  | k + 1 => by
      obtain ⟨_, _, hQQ', _⟩ := sqrtCFState_step_spec hD (show 1 ≤ k + 1 by omega)
      exact hQQ'

private theorem sqrtCFState_dual_snd {D : ℕ} (hD : ¬ IsSquare D) (k : ℕ) :
    (D - (sqrtCFState D (k + 1)).fst ^ 2) / (sqrtCFState D (k + 1)).snd =
      (sqrtCFState D k).snd := by
  obtain ⟨_, hQ_pos, _, _, _, _, _, hdiv⟩ :=
    isReduced_bounds hD (sqrtCFState_isReduced hD (k + 1) (by omega))
  have hmul : (sqrtCFState D (k + 1)).snd *
      ((D - (sqrtCFState D (k + 1)).fst ^ 2) / (sqrtCFState D (k + 1)).snd) =
      (sqrtCFState D (k + 1)).snd * (sqrtCFState D k).snd := by
    rw [hdiv, mul_comm]
    exact (sqrtCFState_mul_snd hD k).symm
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < (sqrtCFState D (k + 1)).snd) hmul

private theorem sqrtCFPeriodLoop_spec (D : ℕ) :
    ∀ (fuel k : ℕ),
      (∃ m : ℕ, 1 ≤ m ∧ m ≤ fuel ∧ (sqrtCFState D (k + m)).snd = 1) →
      let res := sqrtCFPeriodLoop D (sqrtCFState D k).fst (sqrtCFState D k).snd k fuel
      k + 1 ≤ res ∧ res ≤ k + fuel ∧
      (sqrtCFState D res).snd = 1 ∧
      ∀ j : ℕ, k + 1 ≤ j → j < res → (sqrtCFState D j).snd ≠ 1
  | 0, _, ⟨m, hm1, hm0, _⟩ => by omega
  | fuel + 1, k, ⟨m, hm1, hm_le, hm_eq⟩ => by
      dsimp only [sqrtCFPeriodLoop]
      rcases hs : sqrtCFState D k with ⟨P, Q⟩
      rcases hq : quadCFStep D P Q with ⟨a, P', Q'⟩
      have hst1 : sqrtCFState D (k + 1) = (P', Q') := by
        rw [sqrtCFState, hs]
        dsimp only
        rw [hq]
      split_ifs with h1
      · exact ⟨le_rfl, by omega, by rwa [hst1], fun j hj1 hj2 => by omega⟩
      · have hm_ne1 : m ≠ 1 := fun h => h1 (by
          subst h
          rw [hst1] at hm_eq
          exact hm_eq)
        have hex' : ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ fuel ∧ (sqrtCFState D (k + 1 + m')).snd = 1 :=
          ⟨m - 1, by omega, by omega, by rwa [show k + 1 + (m - 1) = k + m by omega]⟩
        have hih := sqrtCFPeriodLoop_spec D fuel (k + 1) hex'
        rw [hst1] at hih
        obtain ⟨hlo, hhi, heq1, hmin⟩ := hih
        refine ⟨by omega, by omega, heq1, fun j hj1 hj_lt => ?_⟩
        by_cases hjk1 : j = k + 1
        · rw [hjk1, hst1]
          exact h1
        · exact hmin j (by omega) hj_lt

private theorem exists_return_le_two_mul {D : ℕ} (hD : ¬ IsSquare D) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ 2 * D ∧ (sqrtCFState D m).snd = 1 := by
  obtain ⟨_, hs_pos, hs_sq_lt, _⟩ := nonsquare_bounds hD
  set s := Nat.sqrt D
  let f : Fin (2 * s ^ 2 + 1) → Fin s × Fin (2 * s) := fun i =>
    let hb := isReduced_bounds hD (sqrtCFState_isReduced hD (i.val + 1) (by omega))
    (⟨(sqrtCFState D (i.val + 1)).fst - 1, by omega⟩,
     ⟨(sqrtCFState D (i.val + 1)).snd - 1, by omega⟩)
  have hcard : Fintype.card (Fin s × Fin (2 * s)) < Fintype.card (Fin (2 * s ^ 2 + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    ring_nf
    omega
  obtain ⟨a, b, hab_ne, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hstate_eq : ∀ x y : Fin (2 * s ^ 2 + 1), f x = f y →
      sqrtCFState D (x.val + 1) = sqrtCFState D (y.val + 1) := by
    intro x y hfxy
    have hfx := congrArg (fun p => p.fst.val) hfxy
    have hfy := congrArg (fun p => p.snd.val) hfxy
    dsimp only [f] at hfx hfy
    have hbx := isReduced_bounds hD (sqrtCFState_isReduced hD (x.val + 1) (by omega))
    have hby := isReduced_bounds hD (sqrtCFState_isReduced hD (y.val + 1) (by omega))
    exact Prod.ext (by omega) (by omega)
  obtain ⟨i, j, hij_lt, hj_le, hij_st⟩ :
      ∃ i j : ℕ, i < j ∧ j ≤ 2 * s ^ 2 ∧ sqrtCFState D (i + 1) = sqrtCFState D (j + 1) := by
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · exact ⟨a.val, b.val, hlt, by omega, hstate_eq a b hfab⟩
    · exact False.elim (Fin.val_ne_of_ne hab_ne heq)
    · exact ⟨b.val, a.val, hgt, by omega, hstate_eq b a hfab.symm⟩
  set m := j - i
  have hm1_eq : sqrtCFState D 1 = sqrtCFState D (m + 1) :=
    sqrtCFState_inj_shift hD i 1 (m + 1) le_rfl (by omega)
      (by rwa [show 1 + i = i + 1 by omega, show (m + 1) + i = j + 1 by omega])
  have hs1_step : (let (_, P', Q') := quadCFStep D s 1; (P', Q')) = sqrtCFState D 1 := by
    rw [(sqrtCFState_one hD).left]
    simp only [quadCFStep, Nat.div_one, mul_one, show s + s - s = s by omega, s]
  have hm_eq_s1 : (s, 1) = sqrtCFState D m :=
    quadCFStep_inj_on_reduced hD (isReduced_sqrt_one hD) (sqrtCFState_isReduced hD m (by omega))
      (hs1_step.trans hm1_eq)
  exact ⟨m, by omega, by nlinarith [Nat.sub_le j i], (congrArg Prod.snd hm_eq_s1).symm⟩

private theorem sqrtCFConv_quad_invariants {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ k : ℕ,
      let ((pPrev, qPrev), (pCur, qCur)) := sqrtCFConvState D k
      pPrev ^ 2 - (D : ℤ) * (qPrev : ℤ) ^ 2 =
        (-1 : ℤ) ^ k * ((sqrtCFState D k).snd : ℤ) ∧
      pCur ^ 2 - (D : ℤ) * (qCur : ℤ) ^ 2 =
        (-1 : ℤ) ^ (k + 1) * ((sqrtCFState D (k + 1)).snd : ℤ) ∧
      pCur * pPrev - (D : ℤ) * (qCur : ℤ) * (qPrev : ℤ) =
        (-1 : ℤ) ^ k * ((sqrtCFState D (k + 1)).fst : ℤ)
  | 0 => by
      obtain ⟨_, _, hs_sq_lt, _⟩ := nonsquare_bounds hD
      simp only [sqrtCFConvState, sqrtCFState, quadCFStep, zero_add, Nat.div_one, mul_one,
        tsub_zero]
      rw [Nat.cast_sub hs_sq_lt.le, Nat.cast_pow]
      exact ⟨by ring, by ring, by ring⟩
  | k + 1 => by
      have ih := sqrtCFConv_quad_invariants hD k
      rcases hst : sqrtCFConvState D k with ⟨⟨p0, q0⟩, ⟨p1, q1⟩⟩
      rw [hst] at ih
      obtain ⟨hprev, hcur, hcross⟩ := ih
      have hstep := sqrtCFState_step_spec hD (show 1 ≤ k + 1 by omega)
      rcases hs1 : sqrtCFState D (k + 1) with ⟨P1, Q1⟩
      rcases hs2 : sqrtCFState D (k + 2) with ⟨P2, Q2⟩
      rw [hs1, hs2] at hstep
      obtain ⟨_, hPP', hQQ', _⟩ := hstep
      have hrb1 := isReduced_bounds hD (sqrtCFState_isReduced hD (k + 1) (by omega))
      rw [hs1] at hrb1
      obtain ⟨_, hQ1_pos, _, _, _, hP1_lt, _, _⟩ := hrb1
      have hrb2 := isReduced_bounds hD (sqrtCFState_isReduced hD (k + 2) (by omega))
      rw [hs2] at hrb2
      obtain ⟨_, _, _, _, _, hP2_lt, _, _⟩ := hrb2
      have hQd_n : (sqrtCFState D k).snd * Q1 = D - P1 ^ 2 := by
        have h := sqrtCFState_mul_snd hD k
        rwa [hs1] at h
      have hPP'_z : (P1 : ℤ) + (P2 : ℤ) = (sqrtCFQuot D (k + 1) : ℤ) * (Q1 : ℤ) := by
        exact_mod_cast hPP'
      have hQQ'_z : (Q1 : ℤ) * (Q2 : ℤ) = (D : ℤ) - (P2 : ℤ) ^ 2 := by
        zify [hP2_lt.le] at hQQ'
        exact hQQ'
      have hQd_z : ((sqrtCFState D k).snd : ℤ) * (Q1 : ℤ) = (D : ℤ) - (P1 : ℤ) ^ 2 := by
        zify [hP1_lt.le] at hQd_n
        exact hQd_n
      rw [hs1] at hcur hcross
      simp only [sqrtCFConvState, hst]
      refine ⟨hcur, ?_, ?_⟩
      · push_cast
        apply mul_left_cancel₀ (by exact_mod_cast (show Q1 ≠ 0 by omega) : (Q1 : ℤ) ≠ 0)
        set a1 : ℤ := (sqrtCFQuot D (k + 1) : ℤ)
        have hP2_eq : (P2 : ℤ) = a1 * (Q1 : ℤ) - (P1 : ℤ) := by linear_combination hPP'_z
        calc (Q1 : ℤ) * ((a1 * p1 + p0) ^ 2 - (D : ℤ) * (a1 * (q1 : ℤ) + (q0 : ℤ)) ^ 2)
            = (Q1 : ℤ) * (a1 ^ 2 * (p1 ^ 2 - (D : ℤ) * (q1 : ℤ) ^ 2) +
                2 * a1 * (p1 * p0 - (D : ℤ) * (q1 : ℤ) * (q0 : ℤ)) +
                (p0 ^ 2 - (D : ℤ) * (q0 : ℤ) ^ 2)) := by ring
          _ = (-1 : ℤ) ^ k * (-(a1 * (Q1 : ℤ)) ^ 2 + 2 * a1 * (Q1 : ℤ) * (P1 : ℤ) +
                ((sqrtCFState D k).snd : ℤ) * (Q1 : ℤ)) := by
              rw [hcur, hcross, hprev, pow_succ]
              ring
          _ = (-1 : ℤ) ^ k * ((Q1 : ℤ) * (Q2 : ℤ)) := by
              rw [hQd_z, hQQ'_z, hP2_eq]
              ring
          _ = (Q1 : ℤ) * ((-1 : ℤ) ^ (k + 1 + 1) * (Q2 : ℤ)) := by
              rw [pow_succ, pow_succ]
              ring
      · push_cast
        have hexp : ((sqrtCFQuot D (k + 1) : ℤ) * p1 + p0) * p1 -
            (D : ℤ) * ((sqrtCFQuot D (k + 1) : ℤ) * (q1 : ℤ) + (q0 : ℤ)) * (q1 : ℤ) =
            (sqrtCFQuot D (k + 1) : ℤ) * (p1 ^ 2 - (D : ℤ) * (q1 : ℤ) ^ 2) +
              (p1 * p0 - (D : ℤ) * (q1 : ℤ) * (q0 : ℤ)) := by ring
        rw [hexp, hcur, hcross, pow_succ]
        linear_combination (-1 : ℤ) ^ k * hPP'_z

/-- J.-L. Lagrange's (1770) periodic `√D` continued-fraction, palindrome, and norm theorem for
every non-square `D : ℕ` (zero `Real`, zero `Complex`):
(1) state invariants `Q_k ∣ D - P_k²`, `1 ≤ Q_k ≤ 2 * ⌊√D⌋`, and `1 ≤ P_k ≤ ⌊√D⌋` (`k ≥ 1`);
(2) `1 ≤ ℓ ≤ 2 * D`, `(P_ℓ, Q_ℓ) = (⌊√D⌋, 1)`, `a_ℓ = 2 * ⌊√D⌋`, exact return `Q_k = 1 ↔ ℓ ∣ k`,
and pure periodicity `a_{k + ℓ} = a_k` for all `k ≥ 1`;
(3) strict central palindrome `a_i = a_{ℓ - i}` for all `1 ≤ i < ℓ`;
(4) exact convergent norm identity `p_k² - D q_k² = (-1)^{k + 1} Q_{k + 1}` for all `k`, giving
`p_{ℓ - 1}² - D q_{ℓ - 1}² = (-1)^ℓ` and `p_{2 ℓ - 1}² - D q_{2 ℓ - 1}² = 1`. -/
theorem lagrange_sqrtCF_periodic_palindrome_and_norm {D : ℕ} (hD : ¬ IsSquare D) :
    let ℓ := sqrtCFPeriod D
    1 ≤ ℓ ∧ ℓ ≤ 2 * D ∧
    (∀ k : ℕ,
      1 ≤ (sqrtCFState D k).snd ∧
      (sqrtCFState D k).snd ≤ 2 * Nat.sqrt D ∧
      (sqrtCFState D k).snd ∣ D - (sqrtCFState D k).fst ^ 2 ∧
      (1 ≤ k → 1 ≤ (sqrtCFState D k).fst ∧ (sqrtCFState D k).fst ≤ Nat.sqrt D)) ∧
    sqrtCFState D ℓ = (Nat.sqrt D, 1) ∧
    sqrtCFQuot D ℓ = 2 * Nat.sqrt D ∧
    (∀ k : ℕ, (sqrtCFState D k).snd = 1 ↔ ℓ ∣ k) ∧
    (∀ k : ℕ, 1 ≤ k → sqrtCFQuot D (k + ℓ) = sqrtCFQuot D k) ∧
    (∀ i : ℕ, 1 ≤ i → i < ℓ → sqrtCFQuot D i = sqrtCFQuot D (ℓ - i)) ∧
    (∀ k : ℕ,
      sqrtCFConvNum D k ^ 2 - (D : ℤ) * (sqrtCFConvDen D k : ℤ) ^ 2 =
        (-1 : ℤ) ^ (k + 1) * ((sqrtCFState D (k + 1)).snd : ℤ)) ∧
    sqrtCFConvNum D (ℓ - 1) ^ 2 - (D : ℤ) * (sqrtCFConvDen D (ℓ - 1) : ℤ) ^ 2 = (-1 : ℤ) ^ ℓ ∧
    sqrtCFConvNum D (2 * ℓ - 1) ^ 2 - (D : ℤ) * (sqrtCFConvDen D (2 * ℓ - 1) : ℤ) ^ 2 = 1 := by
  obtain ⟨_, hs_pos, hs_sq_lt, _⟩ := nonsquare_bounds hD
  set s := Nat.sqrt D
  set ℓ := sqrtCFPeriod D
  obtain ⟨m_ret, hm1, hm_le, hm_snd⟩ := exists_return_le_two_mul hD
  obtain ⟨hℓ_ge1, hℓ_le2D, hℓ_snd1, hℓ_min⟩ :=
    sqrtCFPeriodLoop_spec D (2 * D) 0 ⟨m_ret, hm1, hm_le, by simpa only [zero_add] using hm_snd⟩
  have hℓ_def : sqrtCFPeriodLoop D (sqrtCFState D 0).fst (sqrtCFState D 0).snd 0 (2 * D) = ℓ := rfl
  simp only [zero_add, hℓ_def] at hℓ_ge1 hℓ_le2D hℓ_snd1 hℓ_min
  have hstate_bounds : ∀ k : ℕ,
      1 ≤ (sqrtCFState D k).snd ∧ (sqrtCFState D k).snd ≤ 2 * s ∧
      (sqrtCFState D k).snd ∣ D - (sqrtCFState D k).fst ^ 2 ∧
      (1 ≤ k → 1 ≤ (sqrtCFState D k).fst ∧ (sqrtCFState D k).fst ≤ s) := fun k => by
    cases k with
    | zero =>
        dsimp only [sqrtCFState]
        exact ⟨le_rfl, by omega, one_dvd _, fun h => by omega⟩
    | succ k' =>
        obtain ⟨hP1, hQ1, hPs, hQ2s, _, _, hdvd, _⟩ :=
          isReduced_bounds hD (sqrtCFState_isReduced hD (k' + 1) (by omega))
        exact ⟨hQ1, hQ2s, hdvd, fun _ => ⟨hP1, hPs⟩⟩
  have hstate_ℓ : sqrtCFState D ℓ = (s, 1) := by
    obtain ⟨_, _, hPs, _, hsum_gt, _, _, _⟩ :=
      isReduced_bounds hD (sqrtCFState_isReduced hD ℓ hℓ_ge1)
    exact Prod.ext (by omega) hℓ_snd1
  have hstate_per : ∀ k : ℕ, 1 ≤ k → sqrtCFState D (k + ℓ) = sqrtCFState D k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        rw [Nat.add_comm 1 ℓ, sqrtCFState, hstate_ℓ, (sqrtCFState_one hD).left]
        simp only [quadCFStep, Nat.div_one, mul_one, show s + s - s = s by omega, s]
    | succ k' _ ih =>
        rw [show k' + 1 + ℓ = (k' + ℓ) + 1 by omega, sqrtCFState, ih]
        rfl
  have hrem_per : ∀ r q : ℕ, 1 ≤ r → sqrtCFState D (r + q * ℓ) = sqrtCFState D r := by
    intro r q hr
    induction q with
    | zero => simp only [zero_mul, add_zero]
    | succ q' ih =>
        rw [show r + (q' + 1) * ℓ = (r + q' * ℓ) + ℓ by ring, hstate_per _ (by omega), ih]
  have hret_iff : ∀ k : ℕ, (sqrtCFState D k).snd = 1 ↔ ℓ ∣ k := fun k => by
    constructor
    · intro hsnd1
      by_contra hndvd
      have hrem_pos : 1 ≤ k % ℓ := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
      rw [show k = k % ℓ + (k / ℓ) * ℓ by linarith [Nat.div_add_mod k ℓ],
        hrem_per (k % ℓ) (k / ℓ) hrem_pos] at hsnd1
      exact hℓ_min (k % ℓ) hrem_pos (Nat.mod_lt k (by omega)) hsnd1
    · rintro ⟨q, rfl⟩
      rcases q with _ | q'
      · rfl
      · rw [show ℓ * (q' + 1) = ℓ + q' * ℓ by ring, hrem_per ℓ q' hℓ_ge1, hstate_ℓ]
  have hdual_chain : ∀ j : ℕ, j < ℓ →
      ((sqrtCFState D (j + 1)).fst, (sqrtCFState D j).snd) = sqrtCFState D (ℓ - j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [zero_add, Nat.sub_zero, hstate_ℓ, (sqrtCFState_one hD).left]
        rfl
    | succ j' ih =>
        intro hj_lt
        have hred_dual2 :
            IsReduced D (sqrtCFState D (j' + 2)).fst (sqrtCFState D (j' + 1)).snd := by
          rw [← sqrtCFState_dual_snd hD (j' + 1)]
          exact (isReduced_dual hD (sqrtCFState_isReduced hD (j' + 2) (by omega))).left
        obtain ⟨_, _, _, hrev_j1⟩ := sqrtCFState_step_spec hD (show 1 ≤ j' + 1 by omega)
        have hstep_dual :
            (let (_, P', Q') := quadCFStep D (sqrtCFState D (j' + 2)).fst
              (sqrtCFState D (j' + 1)).snd; (P', Q')) = sqrtCFState D (ℓ - j') := by
          rw [hrev_j1]
          dsimp only
          rw [sqrtCFState_dual_snd hD j']
          exact ih (by omega)
        have hstep_rhs :
            (let (_, P', Q') := quadCFStep D (sqrtCFState D (ℓ - (j' + 1))).fst
              (sqrtCFState D (ℓ - (j' + 1))).snd; (P', Q')) = sqrtCFState D (ℓ - j') :=
          congrArg (sqrtCFState D) (show (ℓ - (j' + 1)) + 1 = ℓ - j' by omega)
        exact quadCFStep_inj_on_reduced hD hred_dual2
          (sqrtCFState_isReduced hD (ℓ - (j' + 1)) (by omega))
          (hstep_dual.trans hstep_rhs.symm)
  have hpal : ∀ i : ℕ, 1 ≤ i → i < ℓ → sqrtCFQuot D i = sqrtCFQuot D (ℓ - i) :=
      fun i hi1 hi_lt => by
    obtain ⟨_, _, _, hrev_i⟩ := sqrtCFState_step_spec hD hi1
    conv_rhs => rw [sqrtCFQuot, ← hdual_chain i hi_lt]
    exact (congrArg Prod.fst hrev_i).symm
  have hnorm : ∀ k : ℕ,
      sqrtCFConvNum D k ^ 2 - (D : ℤ) * (sqrtCFConvDen D k : ℤ) ^ 2 =
        (-1 : ℤ) ^ (k + 1) * ((sqrtCFState D (k + 1)).snd : ℤ) := fun k => by
    obtain ⟨_, hcur, _⟩ := sqrtCFConv_quad_invariants hD k
    exact hcur
  refine ⟨hℓ_ge1, hℓ_le2D, hstate_bounds, hstate_ℓ, ?_, hret_iff,
    fun k hk => by simp only [sqrtCFQuot, hstate_per k hk], hpal, hnorm, ?_, ?_⟩
  · simp only [sqrtCFQuot, hstate_ℓ, Nat.div_one]
    omega
  · rw [hnorm (ℓ - 1), show ℓ - 1 + 1 = ℓ by omega, hℓ_snd1, Nat.cast_one, mul_one]
  · rw [hnorm (2 * ℓ - 1), show 2 * ℓ - 1 + 1 = 2 * ℓ by omega,
      (hret_iff (2 * ℓ)).mpr ⟨2, by ring⟩, Nat.cast_one, mul_one,
      Even.neg_one_pow (⟨ℓ, by ring⟩ : Even (2 * ℓ))]

end Cslib.NumberTheory.ContinuedFractionsAndNegPell
