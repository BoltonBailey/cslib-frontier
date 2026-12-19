/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Defs
public import Mathlib.Data.Nat.Fib.Basic

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Internal Shared Lemmas for Continued Fractions and Periodic `√D`

Internal support module imported privately by `RationalCF`, `DiophantineApprox`, `SqrtCF`, and
`NegativePell` (omitted from the top-level umbrella re-exports).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.ContinuedFractionsAndNegPell.Internal

/-! ### Rational continued-fraction tail, continuant, and Fibonacci helpers -/

/-- Every continued-fraction tail evaluates to a nonnegative rational number. -/
theorem evalCFTail_nonneg : ∀ as : List ℕ, 0 ≤ evalCFTail as
  | [] => le_rfl
  | a :: as => inv_nonneg.mpr (add_nonneg (Nat.cast_nonneg a) (evalCFTail_nonneg as))

/-- The tail of a canonical continued-fraction tail is canonical. -/
theorem isCanonicalCFTail_of_cons {a : ℕ} {as : List ℕ}
    (h : IsCanonicalCFTail (a :: as)) : IsCanonicalCFTail as :=
  ⟨fun x hx => h.left x (List.mem_cons_of_mem a hx), fun hne => by
    have hlast := h.right (List.cons_ne_nil a as)
    rwa [List.getLast_cons hne] at hlast⟩

/-- Every nonempty canonical tail evaluates strictly between `0` and `1`. -/
theorem evalCFTail_pos_and_lt_one :
    ∀ {as : List ℕ}, IsCanonicalCFTail as → as ≠ [] → 0 < evalCFTail as ∧ evalCFTail as < 1
  | [], _, hne => False.elim (hne rfl)
  | [a], hcan, _ => by
      have ha : 2 ≤ a := hcan.right (List.cons_ne_nil a [])
      have ha' : (1 : ℚ) < (a : ℚ) + 0 := by cast_linarith
      exact ⟨inv_pos.mpr (zero_lt_one.trans ha'), inv_lt_one_of_one_lt₀ ha'⟩
  | a :: b :: bs, hcan, _ => by
      have ha : 1 ≤ a := hcan.left a List.mem_cons_self
      have hb := evalCFTail_pos_and_lt_one (isCanonicalCFTail_of_cons hcan) (List.cons_ne_nil b bs)
      have hden : (1 : ℚ) < (a : ℚ) + evalCFTail (b :: bs) := by cast_linarith [hb.left]
      exact ⟨inv_pos.mpr (zero_lt_one.trans hden), inv_lt_one_of_one_lt₀ hden⟩

/-- Every canonical tail evaluates strictly below `1`. -/
theorem evalCFTail_lt_one {as : List ℕ} (hcan : IsCanonicalCFTail as) : evalCFTail as < 1 := by
  by_cases hne : as = []
  · subst hne
    exact zero_lt_one
  · exact (evalCFTail_pos_and_lt_one hcan hne).right

/-- Uniqueness of coprime numerator and positive denominator representing `r : ℚ`. -/
theorem eq_num_den_of_div_eq {r : ℚ} {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hgcd : Int.gcd p q = 1) (heq : r = (p : ℚ) / (q : ℚ)) :
    p = r.num ∧ q = r.den := by
  have hcop : p.natAbs.Coprime q := by
    simpa only [Nat.Coprime, Int.gcd, Int.natAbs_natCast] using hgcd
  have hmk : r = (⟨p, q, by omega, hcop⟩ : ℚ) := by
    rw [Rat.mk_eq_mkRat, Rat.mkRat_eq_div, heq]
  exact ⟨by rw [hmk], by rw [hmk]⟩

/-- Bezout unit identity `|p * b - a * q| = 1` implies `Int.gcd p q = 1`. -/
theorem gcd_eq_one_of_bezout_unit {p a b : ℤ} {q : ℕ}
    (hdet : (p * b - a * (q : ℤ)).natAbs = 1) : Int.gcd p q = 1 := by
  refine Int.isCoprime_iff_gcd_eq_one.mp ?_
  rcases Int.natAbs_eq_iff.mp hdet with h | h
  · exact ⟨b, -a, by linear_combination h⟩
  · exact ⟨-b, a, by linear_combination -h⟩

/-- Continuant unimodular determinant, Fibonacci growth, and Möbius evaluation invariants for
`cfConvState a₀ as k` whenever all partial quotients in `as` are positive. -/
theorem cfConvState_invariants (a₀ : ℤ) {as : List ℕ} (hpos : ∀ a ∈ as, 1 ≤ a) :
    ∀ k : ℕ, k ≤ as.length →
      let ((pPrev, qPrev), (pCur, qCur)) := cfConvState a₀ as k
      pCur * (qPrev : ℤ) - pPrev * (qCur : ℤ) = -((-1 : ℤ) ^ k) ∧
      Nat.fib k ≤ qPrev ∧
      Nat.fib (k + 1) ≤ qCur ∧
      evalCF a₀ as =
        ((pCur : ℚ) + (pPrev : ℚ) * evalCFTail (as.drop k)) /
          ((qCur : ℚ) + (qPrev : ℚ) * evalCFTail (as.drop k))
  | 0, _ => by
      simp only [cfConvState, evalCF, Nat.fib_zero, zero_add, Nat.fib_one, List.drop_zero,
        Int.cast_one, one_mul, Nat.cast_one, Nat.cast_zero, zero_mul, add_zero, div_one, le_rfl]
      exact ⟨by ring, trivial, trivial, trivial⟩
  | k + 1, hk1 => by
      have hk_lt : k < as.length := by omega
      have hdrop : as.drop k = as[k] :: as.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
      have ha1 : 1 ≤ as[k] := hpos as[k] (List.getElem_mem hk_lt)
      rcases hst_k : cfConvState a₀ as k with ⟨⟨pPrev, qPrev⟩, ⟨pCur, qCur⟩⟩
      have ih := cfConvState_invariants a₀ hpos k (by omega)
      rw [hst_k] at ih
      obtain ⟨hdet, hfib_prev, hfib_cur, heval⟩ := ih
      simp only [cfConvState, hst_k, hdrop]
      refine ⟨?_, hfib_cur, ?_, ?_⟩
      · push_cast
        rw [pow_succ]
        linear_combination -hdet
      · rw [Nat.fib_add_two]
        have hmul : 1 * qCur ≤ as[k] * qCur := Nat.mul_le_mul_right _ ha1
        omega
      · rw [heval, hdrop, evalCFTail]
        set t : ℚ := evalCFTail (as.drop (k + 1))
        have ht_nn : 0 ≤ t := evalCFTail_nonneg _
        have hq_ge1 : 1 ≤ qCur := (Nat.fib_pos.mpr (Nat.succ_pos k)).trans_le hfib_cur
        have hat_pos : (0 : ℚ) < (as[k] : ℚ) + t := by cast_linarith
        have hden1_pos : (0 : ℚ) < (qCur : ℚ) + (qPrev : ℚ) * ((as[k] : ℚ) + t)⁻¹ := by
          have : 0 ≤ (qPrev : ℚ) * ((as[k] : ℚ) + t)⁻¹ := by positivity
          cast_linarith
        have hden2_pos : (0 : ℚ) < ((as[k] * qCur + qPrev : ℕ) : ℚ) + (qCur : ℚ) * t := by
          have : 1 ≤ as[k] * qCur + qPrev := by nlinarith
          cast_nlinarith
        rw [div_eq_div_iff hden1_pos.ne' hden2_pos.ne']
        push_cast
        field_simp [hat_pos.ne']
        ring

private theorem fib_euclid_and_tail :
    ∀ k : ℕ,
      euclidSteps (Nat.fib (k + 3)) (Nat.fib (k + 2)) = k + 1 ∧
      ratCFTail (Nat.fib (k + 2)) (Nat.fib (k + 3)) = List.replicate k 1 ++ [2]
  | 0 => by
      simp only [zero_add, show Nat.fib 2 = 1 from rfl, show Nat.fib 3 = 2 from rfl,
        List.replicate_zero, List.nil_append]
      constructor
      · unfold euclidSteps
        simp [euclidSteps]
      · unfold ratCFTail
        simp [ratCFTail]
  | k + 1 => by
      obtain ⟨heu, htail⟩ := fib_euclid_and_tail k
      have hf_lt : Nat.fib (k + 2) < Nat.fib (k + 3) := Nat.fib_lt_fib_succ (by omega)
      have hf_rec : Nat.fib (k + 1 + 3) = Nat.fib (k + 3) + Nat.fib (k + 2) := by
        rw [show k + 1 + 3 = (k + 2) + 2 from rfl, Nat.fib_add_two, add_comm]
      have hf3_pos : 0 < Nat.fib (k + 3) := Nat.fib_pos.mpr (Nat.succ_pos (k + 2))
      have hmod : Nat.fib (k + 1 + 3) % Nat.fib (k + 3) = Nat.fib (k + 2) := by
        rw [hf_rec, Nat.add_mod_left, Nat.mod_eq_of_lt hf_lt]
      have hdiv : Nat.fib (k + 1 + 3) / Nat.fib (k + 3) = 1 := by
        rw [hf_rec, Nat.add_div_left _ hf3_pos, Nat.div_eq_of_lt hf_lt, zero_add]
      constructor
      · rw [show k + 1 + 2 = k + 3 from rfl, euclidSteps]
        simp only [hf3_pos.ne', ↓reduceDIte, hmod, heu]
        omega
      · rw [show k + 1 + 2 = k + 3 from rfl, ratCFTail]
        simp only [hf3_pos.ne', ↓reduceDIte, hdiv, hmod, htail, List.replicate_succ,
          List.cons_append]

/-- Exact Euclidean step count, canonical `ratCF` expansion, and denominator for consecutive
Fibonacci ratios `Nat.fib (k + 2) / Nat.fib (k + 3)`. -/
theorem ratCF_fib_ratio (k : ℕ) :
    euclidSteps (Nat.fib (k + 3)) (Nat.fib (k + 2)) = k + 1 ∧
    ratCF ((Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ)) =
      (0, List.replicate k 1 ++ [2]) ∧
    ((Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ)).den = Nat.fib (k + 3) := by
  obtain ⟨heu, htail⟩ := fib_euclid_and_tail k
  set r : ℚ := (Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ)
  have hf3_ge1 : 1 ≤ Nat.fib (k + 3) := Nat.fib_pos.mpr (Nat.succ_pos (k + 2))
  have hcop : Int.gcd (Nat.fib (k + 2) : ℤ) (Nat.fib (k + 3)) = 1 :=
    Int.gcd_natCast_natCast _ _ ▸ Nat.fib_coprime_fib_succ (k + 2)
  obtain ⟨hnum, hden⟩ := eq_num_den_of_div_eq hf3_ge1 hcop
    (show r = ((Nat.fib (k + 2) : ℤ) : ℚ) / (Nat.fib (k + 3) : ℚ) by
      simp only [r, Int.cast_natCast])
  have hr_lt1 : r < 1 := (div_lt_one (by cast_linarith)).mpr (by
    have := Nat.fib_lt_fib_succ (show 2 ≤ k + 2 by omega)
    cast_linarith)
  have hfl : ⌊r⌋ = 0 :=
    Int.floor_eq_iff.mpr ⟨by positivity, by simpa only [Int.cast_zero, zero_add]⟩
  refine ⟨heu, Prod.ext hfl ?_, hden.symm⟩
  simp only [ratCF, hfl, Int.cast_zero, sub_zero, ← hnum, Int.natAbs_natCast, ← hden, htail]

/-- Elementary linear lower bound `n ≤ Nat.fib (n + 1)` for all `n : ℕ`. -/
theorem fib_succ_ge_self : ∀ n : ℕ, n ≤ Nat.fib (n + 1)
  | 0 | 1 | 2 | 3 => by decide
  | n + 4 => (Nat.le_fib_self (by omega)).trans' (by omega)

/-! ### Non-square bounds and reduced quadratic-irrational invariants for `√D` -/

/-- Reducedness predicate for a Gauss–Lagrange state `(P, Q)` of `√D`. -/
def IsReduced (D P Q : ℕ) : Prop :=
  Q ∣ D - P ^ 2 ∧ P ≤ Nat.sqrt D ∧ Q ≤ P + Nat.sqrt D ∧ Nat.sqrt D < P + Q

/-- Basic strict inequalities for a non-square natural number `D`. -/
theorem nonsquare_bounds {D : ℕ} (hD : ¬ IsSquare D) :
    2 ≤ D ∧ 1 ≤ Nat.sqrt D ∧ (Nat.sqrt D) ^ 2 < D ∧
      D ≤ (Nat.sqrt D) ^ 2 + 2 * Nat.sqrt D := by
  have hge2 : 2 ≤ D := by
    by_contra hlt
    rcases (show D = 0 ∨ D = 1 by omega) with rfl | rfl
    · exact hD ⟨0, rfl⟩
    · exact hD ⟨1, rfl⟩
  have hs_le : (Nat.sqrt D) ^ 2 ≤ D := sq (Nat.sqrt D) ▸ Nat.sqrt_le D
  have hs_lt : D < (Nat.sqrt D + 1) ^ 2 := sq (Nat.sqrt D + 1) ▸ Nat.lt_succ_sqrt D
  exact ⟨hge2, Nat.sqrt_pos.mpr (by omega),
    lt_of_le_of_ne hs_le fun h => hD ⟨Nat.sqrt D, sq (Nat.sqrt D) ▸ h.symm⟩, by nlinarith⟩

/-- Bounds and exact divisibility extracted from a reduced state `IsReduced D P Q`. -/
theorem isReduced_bounds {D P Q : ℕ} (hD : ¬ IsSquare D) (hr : IsReduced D P Q) :
    1 ≤ P ∧ 1 ≤ Q ∧ P ≤ Nat.sqrt D ∧ Q ≤ 2 * Nat.sqrt D ∧ Nat.sqrt D < P + Q ∧
      P ^ 2 < D ∧ Q ∣ D - P ^ 2 ∧ Q * ((D - P ^ 2) / Q) = D - P ^ 2 := by
  obtain ⟨_, _, hs_sq_lt, _⟩ := nonsquare_bounds hD
  obtain ⟨hdvd, hP_le, hQ_le, hsum_gt⟩ := hr
  exact ⟨by omega, by omega, hP_le, by omega, hsum_gt, by nlinarith, hdvd,
    Nat.mul_div_cancel' hdvd⟩

/-- The state `(⌊√D⌋, 1)` is reduced for every non-square `D`. -/
theorem isReduced_sqrt_one {D : ℕ} (hD : ¬ IsSquare D) : IsReduced D (Nat.sqrt D) 1 := by
  obtain ⟨_, hs_pos, _, _⟩ := nonsquare_bounds hD
  exact ⟨one_dvd _, le_rfl, by omega, by omega⟩

/-- Dual reflection `(P, Q) ↦ (P, (D - P²) / Q)` is an involution on reduced states. -/
theorem isReduced_dual {D P Q : ℕ} (hD : ¬ IsSquare D) (hr : IsReduced D P Q) :
    IsReduced D P ((D - P ^ 2) / Q) ∧ (D - P ^ 2) / ((D - P ^ 2) / Q) = Q := by
  obtain ⟨_, _, hs_sq_lt, hD_upper⟩ := nonsquare_bounds hD
  obtain ⟨_, hQ_pos, hP_le, _, _, hP2_lt, _, hmul⟩ := isReduced_bounds hD hr
  obtain ⟨_, _, hQ_le, hsum_gt⟩ := hr
  set Q' := (D - P ^ 2) / Q
  have hmul' : Q * Q' = D - P ^ 2 := hmul
  have hQ'_pos : 1 ≤ Q' := by
    rcases Nat.eq_zero_or_pos Q' with hQ'0 | hpos
    · rw [hQ'0, mul_zero] at hmul'
      omega
    · exact hpos
  have hdvd' : Q' ∣ D - P ^ 2 := ⟨Q, by rw [mul_comm, hmul']⟩
  have hQ'_le : Q' ≤ P + Nat.sqrt D := by
    by_contra hgt
    have hprod : (Nat.sqrt D - P + 1) * (P + Nat.sqrt D + 1) ≤ Q * Q' :=
      Nat.mul_le_mul (by omega) (by omega)
    have hid : (Nat.sqrt D - P + 1) * (P + Nat.sqrt D + 1) =
        (Nat.sqrt D) ^ 2 + 2 * Nat.sqrt D + 1 - P ^ 2 := by
      zify [hP_le, show P ^ 2 ≤ (Nat.sqrt D) ^ 2 + 2 * Nat.sqrt D + 1 by nlinarith]
      ring
    omega
  have hsum_gt' : Nat.sqrt D < P + Q' := by
    by_contra hle
    have hprod : Q * Q' ≤ (P + Nat.sqrt D) * (Nat.sqrt D - P) :=
      Nat.mul_le_mul hQ_le (by omega)
    have hid : (P + Nat.sqrt D) * (Nat.sqrt D - P) = (Nat.sqrt D) ^ 2 - P ^ 2 := by
      zify [hP_le, show P ^ 2 ≤ (Nat.sqrt D) ^ 2 by nlinarith]
      ring
    omega
  refine ⟨⟨hdvd', hP_le, hQ'_le, hsum_gt'⟩, ?_⟩
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q')
    (by rw [Nat.mul_div_cancel' hdvd', mul_comm, hmul'])

/-- One Gauss–Lagrange step preserves reducedness and satisfies exact recurrence and reversal
identities. -/
theorem quadCFStep_reduced {D P Q : ℕ} (hD : ¬ IsSquare D) (hr : IsReduced D P Q) :
    let (a, P', Q') := quadCFStep D P Q
    1 ≤ a ∧
    P + P' = a * Q ∧
    Q * Q' = D - P' ^ 2 ∧
    IsReduced D P' Q' ∧
    quadCFStep D P' Q = (a, P, (D - P ^ 2) / Q) := by
  set s := Nat.sqrt D
  obtain ⟨_, _, hs_sq_lt, _⟩ := nonsquare_bounds hD
  obtain ⟨_, hQ_pos, hP_le, _, hsum_gt, hP2_lt, hdvd, _⟩ := isReduced_bounds hD hr
  obtain ⟨_, _, hQ_le, _⟩ := hr
  set a := (P + s) / Q
  set P' := a * Q - P
  have ha_ge1 : 1 ≤ a := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdiv_le : a * Q ≤ P + s := Nat.div_mul_le_self (P + s) Q
  have hdiv_gt : P + s < (a + 1) * Q := by
    have hm : Q * a + (P + s) % Q = P + s := Nat.div_add_mod (P + s) Q
    have hlt := Nat.mod_lt (P + s) (show 0 < Q by omega)
    nlinarith
  have hP_lt_aQ : P < a * Q := by nlinarith
  have hPP' : P + P' = a * Q := by omega
  have hP'_le : P' ≤ s := by omega
  have hP'2_lt : P' ^ 2 < D := by nlinarith
  have hdvd_P' : Q ∣ D - P' ^ 2 := by
    obtain ⟨c, hc⟩ := hdvd
    have hc_z : (D : ℤ) - (P : ℤ) ^ 2 = (Q : ℤ) * (c : ℤ) := by
      zify [hP2_lt.le] at hc
      exact hc
    have hdiff_z : (D : ℤ) - (P' : ℤ) ^ 2 =
        (Q : ℤ) * ((c : ℤ) + 2 * (a : ℤ) * (P : ℤ) - (a : ℤ) ^ 2 * (Q : ℤ)) := by
      have hPP'_z : (P' : ℤ) = (a : ℤ) * (Q : ℤ) - (P : ℤ) := by omega
      rw [hPP'_z]
      linear_combination hc_z
    refine Int.natCast_dvd_natCast.mp ?_
    rw [Nat.cast_sub hP'2_lt.le, Nat.cast_pow]
    exact ⟨_, hdiff_z⟩
  have hred_next : IsReduced D P' ((D - P' ^ 2) / Q) :=
    (isReduced_dual hD ⟨hdvd_P', hP'_le, by nlinarith, by nlinarith⟩).left
  refine ⟨ha_ge1, hPP', Nat.mul_div_cancel' hdvd_P', hred_next, ?_⟩
  have hrev_div : (P' + s) / Q = a := by
    rw [show P' + s = (s - P) + a * Q by omega, mul_comm a Q, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add]
  dsimp only [quadCFStep]
  change ((P' + s) / Q, ((P' + s) / Q) * Q - P', (D - (((P' + s) / Q) * Q - P') ^ 2) / Q) =
    (a, P, (D - P ^ 2) / Q)
  rw [hrev_div, show a * Q - P' = P by omega]

/-- Explicit value and reducedness of `sqrtCFState D 1`. -/
theorem sqrtCFState_one {D : ℕ} (hD : ¬ IsSquare D) :
    sqrtCFState D 1 = (Nat.sqrt D, D - (Nat.sqrt D) ^ 2) ∧
    IsReduced D (sqrtCFState D 1).fst (sqrtCFState D 1).snd := by
  obtain ⟨_, _, hs_sq_lt, hD_upper⟩ := nonsquare_bounds hD
  have hst1 : sqrtCFState D 1 = (Nat.sqrt D, D - (Nat.sqrt D) ^ 2) := by
    simp only [sqrtCFState, quadCFStep, zero_add, Nat.div_one, mul_one, tsub_zero]
  rw [hst1]
  exact ⟨rfl, ⟨dvd_rfl, le_rfl, by omega, by omega⟩⟩

/-- Every Gauss–Lagrange state `sqrtCFState D k` (`k ≥ 1`) is reduced. -/
theorem sqrtCFState_isReduced {D : ℕ} (hD : ¬ IsSquare D) :
    ∀ k : ℕ, 1 ≤ k → IsReduced D (sqrtCFState D k).fst (sqrtCFState D k).snd
  | 0, hk => by omega
  | 1, _ => (sqrtCFState_one hD).right
  | k + 2, _ => by
      have ih := sqrtCFState_isReduced hD (k + 1) (by omega)
      rcases hs : sqrtCFState D (k + 1) with ⟨P, Q⟩
      rw [hs] at ih
      have hstep := quadCFStep_reduced hD ih
      rcases hq : quadCFStep D P Q with ⟨a, P', Q'⟩
      dsimp only at hstep
      rw [hq] at hstep
      obtain ⟨_, _, _, hred, _⟩ := hstep
      have heq : sqrtCFState D (k + 2) = (P', Q') := by
        rw [sqrtCFState, hs]
        dsimp only
        rw [hq]
      rw [heq]
      exact hred

/-- Recurrence, divisibility, positivity, and reversal identities for step `k → k + 1` (`k ≥ 1`)
of `sqrtCFState D`. -/
theorem sqrtCFState_step_spec {D : ℕ} (hD : ¬ IsSquare D) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ sqrtCFQuot D k ∧
    (sqrtCFState D k).fst + (sqrtCFState D (k + 1)).fst =
      sqrtCFQuot D k * (sqrtCFState D k).snd ∧
    (sqrtCFState D k).snd * (sqrtCFState D (k + 1)).snd =
      D - (sqrtCFState D (k + 1)).fst ^ 2 ∧
    quadCFStep D (sqrtCFState D (k + 1)).fst (sqrtCFState D k).snd =
      (sqrtCFQuot D k, (sqrtCFState D k).fst,
        (D - (sqrtCFState D k).fst ^ 2) / (sqrtCFState D k).snd) := by
  have hr := sqrtCFState_isReduced hD k hk
  rcases hs : sqrtCFState D k with ⟨P, Q⟩
  rw [hs] at hr
  have hstep := quadCFStep_reduced hD hr
  rcases hq : quadCFStep D P Q with ⟨a, P', Q'⟩
  have ha : sqrtCFQuot D k = a := by
    have h1 := congrArg Prod.fst hq
    simpa only [sqrtCFQuot, hs, quadCFStep] using h1
  have hst1 : sqrtCFState D (k + 1) = (P', Q') := by
    rw [sqrtCFState, hs]
    dsimp only
    rw [hq]
  dsimp only at hstep
  rw [hq] at hstep
  obtain ⟨ha1, hPP', hQQ', _, hrev⟩ := hstep
  rw [hst1, ha]
  exact ⟨ha1, hPP', hQQ', hrev⟩

end Cslib.NumberTheory.ContinuedFractionsAndNegPell.Internal
