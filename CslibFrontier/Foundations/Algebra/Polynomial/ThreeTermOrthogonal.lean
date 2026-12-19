/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Tridiagonal
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite discrete three-term orthogonal polynomial families

Provides a reusable structure `Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily` capturing finite
real orthogonal polynomial families `(P_0, …, P_N)` satisfying a three-term recurrence
`X * P_k = a_k * P_{k+1} + b_k * P_k + c_k * P_{k-1}` (`a_k < 0`, `c_{k+1} < 0`) with dual norm
weights `ν_k` balancing `ν_{k+1} c_{k+1} = ν_k a_k` and discrete orthogonality on `{0, …, N}`
(covering classical discrete families such as binary Krawtchouk and Johnson-scheme Hahn
polynomials).

## Main definitions

* `Cslib.ThreeTermOrthogonal.smallestRoot`: the smallest real root of `P k` (defaulting to `0`).
* `Cslib.ThreeTermOrthogonal.DiscreteThreeTermFamily`: bundled orthogonal polynomial family data.

## Main results

* `DiscreteThreeTermFamily.christoffel_darboux`: the Christoffel–Darboux identity.
* `DiscreteThreeTermFamily.roots_card_and_Ioo`, `DiscreteThreeTermFamily.nodup_roots`: `P_k`
  (`k ≤ N`) has `k` distinct simple real roots strictly inside `(0, N)`.
* `DiscreteThreeTermFamily.smallestRoot_succ_lt`,
  `DiscreteThreeTermFamily.eval_neg_of_mem_Ioo_smallestRoot`,
  `DiscreteThreeTermFamily.one_le_smallestRoot_of_eval_one_nonneg`: strict interlacing, sign
  characterization between consecutive smallest roots, and `1 ≤ r₁(k)` criterion.
* `DiscreteThreeTermFamily.rayleigh_bound`: homogeneous Jacobi tridiagonal Rayleigh-quotient upper
  bound on `r₁(t)`.
-/

public section

namespace Cslib.ThreeTermOrthogonal

open Finset Polynomial

/-- The smallest real root `r₁(k)` of `P k` (defaulting to `0` when the root set is empty). -/
@[expose] noncomputable def smallestRoot (P : ℕ → Polynomial ℝ) (k : ℕ) : ℝ :=
  if h : (P k).roots.toFinset.Nonempty then (P k).roots.toFinset.min' h else 0

/-- A finite real orthogonal polynomial family `poly 0, …, poly N` orthogonal on `{0, …, N}`
with respect to `weight`, satisfying the three-term recurrence
`X * poly k = a k * poly (k + 1) + b k * poly k + c k * poly (k - 1)` for `k < N` with negative
off-diagonal coefficients `a k < 0`, `c (k + 1) < 0` and dual weights `dualWeight` balancing
`dualWeight (k + 1) * c (k + 1) = dualWeight k * a k`. -/
structure DiscreteThreeTermFamily (N : ℕ) where
  /-- The polynomial sequence `P_k ∈ ℝ[X]`. -/
  poly : ℕ → Polynomial ℝ
  /-- Upper three-term recurrence coefficient `a_k` (negative for `k < N`). -/
  a : ℕ → ℝ
  /-- Diagonal three-term recurrence coefficient `b_k`. -/
  b : ℕ → ℝ
  /-- Lower three-term recurrence coefficient `c_k` (negative for `1 ≤ k ≤ N`). -/
  c : ℕ → ℝ
  /-- Discrete orthogonality weights on `{0, …, N}`. -/
  weight : ℕ → ℝ
  /-- Dual norm weights `ν_k` satisfying `ν_0 = 1` and `ν_{k+1} c_{k+1} = ν_k a_k`. -/
  dualWeight : ℕ → ℝ
  /-- Normalization `P_0 = 1`. -/
  poly_zero : poly 0 = 1
  /-- Exact degree `natDegree (P_k) = k` for `k ≤ N`. -/
  natDegree_poly : ∀ k ≤ N, (poly k).natDegree = k
  /-- Strict positivity `P_k(0) > 0` for `k ≤ N`. -/
  eval_zero_pos : ∀ k ≤ N, 0 < (poly k).eval 0
  /-- Nonnegativity of discrete weights on `{0, …, N}`. -/
  weight_nonneg : ∀ i ≤ N, 0 ≤ weight i
  /-- Strict positivity of the weight at `0`. -/
  weight_zero_pos : 0 < weight 0
  /-- Discrete orthogonality of `P_k` against every polynomial of degree `< k` (`k ≤ N`). -/
  orth_poly : ∀ {k : ℕ} {Q : Polynomial ℝ}, k ≤ N → Q.natDegree < k →
    ∑ i ∈ range (N + 1), weight i * (poly k).eval (i : ℝ) * Q.eval (i : ℝ) = 0
  /-- Dual-weight normalization `ν_0 = 1`. -/
  dualWeight_zero : dualWeight 0 = 1
  /-- Positivity of dual weights `ν_k > 0` for `k ≤ N`. -/
  dualWeight_pos : ∀ k ≤ N, 0 < dualWeight k
  /-- Negativity of `a_k` for `k < N`. -/
  a_neg : ∀ k < N, a k < 0
  /-- Negativity of `c_k` for `1 ≤ k ≤ N`. -/
  c_neg : ∀ k, 1 ≤ k → k ≤ N → c k < 0
  /-- Base three-term recurrence at `k = 0`. -/
  three_term_zero : 1 ≤ N → X * poly 0 = C (a 0) * poly 1 + C (b 0) * poly 0
  /-- General three-term recurrence for `1 ≤ k < N`. -/
  three_term : ∀ k, 1 ≤ k → k < N →
    X * poly k = C (a k) * poly (k + 1) + C (b k) * poly k + C (c k) * poly (k - 1)
  /-- Symmetrizing balance `ν_{k+1} c_{k+1} = ν_k a_k` for `k < N`. -/
  dualWeight_mul_c : ∀ k < N, dualWeight (k + 1) * c (k + 1) = dualWeight k * a k

namespace DiscreteThreeTermFamily

variable {N : ℕ} (F : DiscreteThreeTermFamily N)

/-- Every `F.poly k` (`k ≤ N`) is nonzero. -/
theorem poly_ne_zero {k : ℕ} (hk : k ≤ N) : F.poly k ≠ 0 := fun h => by
  have hpos := F.eval_zero_pos k hk
  rw [h, eval_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **Christoffel–Darboux identity** for any `DiscreteThreeTermFamily`:
`(-a_t) ν_t (P_{t+1}(x) P_t(a) - P_t(x) P_{t+1}(a)) = (a - x) ∑_{k ≤ t} ν_k P_k(x) P_k(a)`. -/
theorem christoffel_darboux {t : ℕ} (ht : t < N) (x a : ℝ) :
    (-F.a t) * F.dualWeight t *
        ((F.poly (t + 1)).eval x * (F.poly t).eval a -
          (F.poly t).eval x * (F.poly (t + 1)).eval a) =
      (a - x) * ∑ k ∈ range (t + 1),
        F.dualWeight k * (F.poly k).eval x * (F.poly k).eval a := by
  induction t with
  | zero =>
    simp only [F.dualWeight_zero, F.poly_zero, eval_one, one_mul, mul_one, zero_add,
      sum_range_one]
    have h0x := congrArg (eval x) (F.three_term_zero (by omega))
    have h0a := congrArg (eval a) (F.three_term_zero (by omega))
    simp only [eval_mul, eval_X, F.poly_zero, mul_one, eval_add, eval_C] at h0x h0a
    linarith
  | succ k ih =>
    have hih := ih (by omega)
    rw [sum_range_succ, mul_add, ← hih]
    have hkx := congrArg (eval x) (F.three_term (k + 1) (Nat.succ_pos k) ht)
    have hka := congrArg (eval a) (F.three_term (k + 1) (Nat.succ_pos k) ht)
    simp only [eval_mul, eval_X, eval_add, eval_C, Nat.add_sub_cancel] at hkx hka
    have hstep :
        x * ((F.poly (k + 1)).eval x * (F.poly (k + 1)).eval a) -
          a * ((F.poly (k + 1)).eval x * (F.poly (k + 1)).eval a) =
        F.a (k + 1) *
            ((F.poly (k + 2)).eval x * (F.poly (k + 1)).eval a -
              (F.poly (k + 1)).eval x * (F.poly (k + 2)).eval a) +
          F.c (k + 1) *
            ((F.poly k).eval x * (F.poly (k + 1)).eval a -
              (F.poly (k + 1)).eval x * (F.poly k).eval a) := by
      linear_combination (F.poly (k + 1)).eval a * hkx - (F.poly (k + 1)).eval x * hka
    have hrel := F.dualWeight_mul_c k (by omega)
    linear_combination F.dualWeight (k + 1) * hstep -
      ((F.poly (k + 1)).eval x * (F.poly k).eval a -
        (F.poly k).eval x * (F.poly (k + 1)).eval a) * hrel

private theorem poly_same_sign_on_Icc {P : Polynomial ℝ} {a b : ℝ}
    (hno : ∀ x ∈ Set.Ioo a b, P.eval x ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    0 ≤ P.eval a * P.eval x := by
  by_contra hlt
  have hneg : P.eval a * P.eval x < 0 := lt_of_not_ge hlt
  have ha0 : P.eval a ≠ 0 := by intro h; simp [h] at hneg
  have hx0 : P.eval x ≠ 0 := by intro h; simp [h] at hneg
  have hax : a < x := by
    rcases hx.1.eq_or_lt with rfl | hlt'
    · exact absurd (sq_nonneg (P.eval a)) (by nlinarith)
    · exact hlt'
  have hcont : ContinuousOn (fun y => P.eval y) (Set.Icc a x) :=
    (Polynomial.continuous P).continuousOn
  have hc : ∃ c ∈ Set.Icc a x, P.eval c = 0 := by
    rcases mul_neg_iff.mp hneg with ⟨ha_pos, hx_neg⟩ | ⟨ha_neg, hx_pos⟩
    · exact intermediate_value_Icc' hax.le hcont ⟨hx_neg.le, ha_pos.le⟩
    · exact intermediate_value_Icc hax.le hcont ⟨ha_neg.le, hx_pos.le⟩
  rcases hc with ⟨c, hcI, hc0⟩
  have hca : c ≠ a := fun h => ha0 (h ▸ hc0)
  have hcx : c ≠ x := fun h => hx0 (h ▸ hc0)
  exact hno c ⟨lt_of_le_of_ne hcI.1 hca.symm,
    lt_of_lt_of_le (lt_of_le_of_ne hcI.2 hcx) hx.2⟩ hc0

/-- For `k ≤ N`, `F.poly k` has exactly `k` real roots (counted with multiplicity), all strictly
inside `(0, N)`. -/
theorem roots_card_and_Ioo {k : ℕ} (hk : k ≤ N) :
    (F.poly k).roots.card = k ∧ ∀ r ∈ (F.poly k).roots, 0 < r ∧ r < (N : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [F.poly_zero]
  let T : Multiset ℝ := (F.poly k).roots.filter (fun r => 0 < r ∧ r < (N : ℝ))
  have hTle : T ≤ (F.poly k).roots := Multiset.filter_le _ _
  have hcard_le : (F.poly k).roots.card ≤ k :=
    (card_roots' _).trans_eq (F.natDegree_poly k hk)
  have hTcard : T.card = k := by
    by_contra hne
    have hlt : T.card < k :=
      lt_of_le_of_ne ((Multiset.card_le_card hTle).trans hcard_le) hne
    let Q : Polynomial ℝ := (T.map fun r => X - C r).prod
    have hQdeg : Q.natDegree = T.card := natDegree_multiset_prod_X_sub_C_eq_card T
    have hpk_ne : F.poly k ≠ 0 := F.poly_ne_zero hk
    obtain ⟨R, hQR⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hpk_ne T).mpr hTle
    have hRne : R ≠ 0 := fun h => hpk_ne (by rw [hQR, h, mul_zero])
    have hroots_eq : (F.poly k).roots = T + R.roots := by
      rw [hQR, roots_mul (by rw [← hQR]; exact hpk_ne), roots_multiset_prod_X_sub_C]
    have hRno : ∀ x ∈ Set.Ioo (0 : ℝ) (N : ℝ), R.eval x ≠ 0 := by
      intro x hx hRx0
      have hxR : x ∈ R.roots := (mem_roots hRne).mpr hRx0
      have hc := congrArg (Multiset.count x) hroots_eq
      rw [Multiset.count_add, Multiset.count_filter_of_pos ⟨hx.1, hx.2⟩] at hc
      have hcnt0 : R.roots.count x = 0 := by omega
      exact (Multiset.count_pos.mpr hxR).ne' hcnt0
    have hsign : ∀ i ∈ range (N + 1), 0 ≤ R.eval 0 * R.eval (i : ℝ) := fun i hi =>
      poly_same_sign_on_Icc hRno
        ⟨Nat.cast_nonneg i, Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hi))⟩
    have hQR0 : Q.eval 0 * R.eval 0 = (F.poly k).eval 0 := by rw [← eval_mul, ← hQR]
    have hsum0 :
        R.eval 0 * ∑ i ∈ range (N + 1),
            F.weight i * (F.poly k).eval (i : ℝ) * Q.eval (i : ℝ) = 0 := by
      rw [F.orth_poly hk (hQdeg.trans_lt hlt), mul_zero]
    have hsum_eq :
        R.eval 0 * ∑ i ∈ range (N + 1),
            F.weight i * (F.poly k).eval (i : ℝ) * Q.eval (i : ℝ) =
          ∑ i ∈ range (N + 1),
            F.weight i * (Q.eval (i : ℝ)) ^ 2 * (R.eval 0 * R.eval (i : ℝ)) := by
      sum_ring [hQR, eval_mul]
    have hnn : ∀ i ∈ range (N + 1),
        0 ≤ F.weight i * (Q.eval (i : ℝ)) ^ 2 * (R.eval 0 * R.eval (i : ℝ)) :=
      fun i hi => mul_nonneg (mul_nonneg (F.weight_nonneg i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
        (sq_nonneg _)) (hsign i hi)
    have h0_le := single_le_sum hnn (mem_range.mpr (Nat.succ_pos N))
    simp only [Nat.cast_zero] at h0_le
    have h0_pos : 0 < F.weight 0 * (Q.eval 0) ^ 2 * (R.eval 0 * R.eval 0) := by
      have hsq : F.weight 0 * (Q.eval 0) ^ 2 * (R.eval 0 * R.eval 0) =
          F.weight 0 * ((F.poly k).eval 0) ^ 2 := by
        rw [← hQR0]; ring
      rw [hsq]
      exact mul_pos F.weight_zero_pos (sq_pos_of_pos (F.eval_zero_pos k hk))
    linarith
  have hTeq : T = (F.poly k).roots := Multiset.eq_of_le_of_card_le hTle (by omega)
  refine ⟨by rw [← hTeq, hTcard], fun r hr => ?_⟩
  rw [← hTeq] at hr
  exact (Multiset.mem_filter.mp hr).2

/-- All `k` real roots of `F.poly k` (`k ≤ N`) are simple (distinct). -/
theorem nodup_roots {k : ℕ} (hk : k ≤ N) : (F.poly k).roots.Nodup := by
  by_contra hnd
  rw [Multiset.nodup_iff_count_le_one] at hnd
  push Not at hnd
  obtain ⟨r, hr_cnt⟩ := hnd
  obtain ⟨hcard, hIoo⟩ := F.roots_card_and_Ioo hk
  have hpk_ne : F.poly k ≠ 0 := F.poly_ne_zero hk
  have hrmem : r ∈ (F.poly k).roots := Multiset.count_pos.mp (by omega)
  have hrcnt_erase : 1 ≤ ((F.poly k).roots.erase r).count r := by
    rw [Multiset.count_erase_self]; omega
  have hr_mem_erase : r ∈ (F.poly k).roots.erase r := Multiset.count_pos.mp (by omega)
  let T' : Multiset ℝ := ((F.poly k).roots.erase r).erase r
  have hsplit : r ::ₘ (r ::ₘ T') = (F.poly k).roots := by
    rw [Multiset.cons_erase hr_mem_erase, Multiset.cons_erase hrmem]
  have hT'card : T'.card + 2 = k := by
    have := congrArg Multiset.card hsplit
    simpa [T', hcard] using this
  let Q' : Polynomial ℝ := (T'.map fun a => X - C a).prod
  have hQ'deg : Q'.natDegree = T'.card := natDegree_multiset_prod_X_sub_C_eq_card T'
  let D : Polynomial ℝ := Q' * (X - C r) ^ 2
  have hD_eq : D = (((r ::ₘ (r ::ₘ T')).map fun a => X - C a).prod) := by
    simp only [D, Q', Multiset.map_cons, Multiset.prod_cons]; ring
  have hD_dvd : D ∣ F.poly k := by
    rw [hD_eq, hsplit]
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hpk_ne _).mpr le_rfl
  obtain ⟨R', hDR'⟩ := hD_dvd
  have hD_ne : D ≠ 0 := fun h => hpk_ne (by rw [hDR', h, zero_mul])
  have hR'_ne : R' ≠ 0 := fun h => hpk_ne (by rw [hDR', h, mul_zero])
  have hD_deg : D.natDegree = k := by
    rw [hD_eq, hsplit, natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  have hR'_deg : R'.natDegree = 0 := by
    have hmul := natDegree_mul hD_ne hR'_ne
    rw [← hDR', F.natDegree_poly k hk, hD_deg] at hmul
    omega
  let c : ℝ := R'.coeff 0
  have hc : R' = C c := eq_C_of_natDegree_eq_zero hR'_deg
  have hc_ne : c ≠ 0 := fun h => hR'_ne (by rw [hc, h, C_0])
  have hsum0 :
      c * ∑ i ∈ range (N + 1), F.weight i * (F.poly k).eval (i : ℝ) * Q'.eval (i : ℝ) = 0 := by
    rw [F.orth_poly hk (hQ'deg.trans_lt (by omega)), mul_zero]
  have hsum_sq :
      c * ∑ i ∈ range (N + 1), F.weight i * (F.poly k).eval (i : ℝ) * Q'.eval (i : ℝ) =
        ∑ i ∈ range (N + 1), F.weight i * (Q'.eval (i : ℝ) * ((i : ℝ) - r) * c) ^ 2 := by
    sum_ring [hDR', hc, D, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  have hnn : ∀ i ∈ range (N + 1),
      0 ≤ F.weight i * (Q'.eval (i : ℝ) * ((i : ℝ) - r) * c) ^ 2 := fun i hi =>
    mul_nonneg (F.weight_nonneg i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (sq_nonneg _)
  have h0_le := single_le_sum hnn (mem_range.mpr (Nat.succ_pos N))
  simp only [Nat.cast_zero] at h0_le
  have hpk0 := F.eval_zero_pos k hk
  rw [hDR', hc] at hpk0
  simp only [D, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hpk0
  have hQ'0_ne : Q'.eval 0 ≠ 0 := fun h => by simp [h] at hpk0
  have hr0_ne : (0 : ℝ) - r ≠ 0 := by linarith [(hIoo r hrmem).1]
  have h0_pos : 0 < F.weight 0 * (Q'.eval 0 * ((0 : ℝ) - r) * c) ^ 2 :=
    mul_pos F.weight_zero_pos (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hQ'0_ne hr0_ne) hc_ne))
  linarith

private theorem roots_toFinset_nonempty {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    (F.poly k).roots.toFinset.Nonempty := by
  have hcard := (F.roots_card_and_Ioo hk).1
  have hne : (F.poly k).roots ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at hcard; omega
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  exact ⟨r, Multiset.mem_toFinset.mpr hr⟩

theorem smallestRoot_mem_roots {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    smallestRoot F.poly k ∈ (F.poly k).roots := by
  have hne := F.roots_toFinset_nonempty hk1 hk
  rw [smallestRoot, dite_eq_left hne]
  exact Multiset.mem_toFinset.mp (min'_mem _ hne)

theorem eval_smallestRoot_eq_zero {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    (F.poly k).eval (smallestRoot F.poly k) = 0 :=
  (mem_roots (F.poly_ne_zero hk)).mp (F.smallestRoot_mem_roots hk1 hk)

theorem smallestRoot_mem_Ioo {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    smallestRoot F.poly k ∈ Set.Ioo (0 : ℝ) (N : ℝ) :=
  (F.roots_card_and_Ioo hk).2 _ (F.smallestRoot_mem_roots hk1 hk)

theorem smallestRoot_le_of_isRoot {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) {x : ℝ}
    (hx : (F.poly k).eval x = 0) :
    smallestRoot F.poly k ≤ x := by
  have hne := F.roots_toFinset_nonempty hk1 hk
  rw [smallestRoot, dite_eq_left hne]
  exact min'_le _ _ (Multiset.mem_toFinset.mpr ((mem_roots (F.poly_ne_zero hk)).mpr hx))

theorem eval_pos_of_lt_smallestRoot {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) {x : ℝ}
    (hx : x < smallestRoot F.poly k) :
    0 < (F.poly k).eval x := by
  by_contra hle
  have hne : (F.poly k).eval x ≠ 0 :=
    fun h => absurd (F.smallestRoot_le_of_isRoot hk1 hk h) (not_le_of_gt hx)
  have hneg : (F.poly k).eval x < 0 := lt_of_le_of_ne (le_of_not_gt hle) hne
  have h0pos := F.eval_zero_pos k hk
  have hr1_pos := (F.smallestRoot_mem_Ioo hk1 hk).1
  rcases le_total x 0 with hx0 | h0x
  · obtain ⟨c, hcI, hc0⟩ :=
      intermediate_value_Icc hx0 (Polynomial.continuous (F.poly k)).continuousOn
        ⟨hneg.le, h0pos.le⟩
    exact absurd (F.smallestRoot_le_of_isRoot hk1 hk hc0) (not_le_of_gt (hcI.2.trans_lt hr1_pos))
  · obtain ⟨c, hcI, hc0⟩ :=
      intermediate_value_Icc' h0x (Polynomial.continuous (F.poly k)).continuousOn
        ⟨hneg.le, h0pos.le⟩
    exact absurd (F.smallestRoot_le_of_isRoot hk1 hk hc0) (not_le_of_gt (hcI.2.trans_lt hx))

private theorem cd_sum_at_pos {k : ℕ} (hk : k ≤ N) (u : ℝ) :
    1 ≤ ∑ j ∈ range (k + 1), F.dualWeight j * ((F.poly j).eval u) ^ 2 := by
  have hnn : ∀ j ∈ range (k + 1), 0 ≤ F.dualWeight j * ((F.poly j).eval u) ^ 2 := fun j hj =>
    mul_nonneg (F.dualWeight_pos j (by have := mem_range.mp hj; omega)).le (sq_nonneg _)
  have h0 := single_le_sum hnn (mem_range.mpr (Nat.succ_pos k))
  simpa [F.dualWeight_zero, F.poly_zero] using h0

private theorem exists_cd_sum_pos_near {k : ℕ} (hk : k ≤ N) (a : ℝ) :
    ∃ δ > 0, ∀ x : ℝ, |x - a| < δ →
      0 < ∑ j ∈ range (k + 1), F.dualWeight j * (F.poly j).eval x * (F.poly j).eval a := by
  let fp : Polynomial ℝ :=
    ∑ j ∈ range (k + 1), C (F.dualWeight j * (F.poly j).eval a) * F.poly j
  have hfeq : ∀ x : ℝ, fp.eval x =
      ∑ j ∈ range (k + 1), F.dualWeight j * (F.poly j).eval x * (F.poly j).eval a := fun x => by
    simp only [fp, Polynomial.eval_finsetSum, eval_mul, eval_C]
    exact sum_congr rfl fun j _ => by ring
  have hfa : 1 ≤ fp.eval a := by
    rw [hfeq a]
    simpa [mul_assoc, sq] using F.cd_sum_at_pos hk a
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.continuousAt_iff.mp (Polynomial.continuous fp).continuousAt (1 / 2) (by norm_num)
  refine ⟨δ, hδpos, fun x hx => ?_⟩
  rw [← hfeq x]
  have h := (abs_lt.mp (hδ (by simpa [Real.dist_eq] using hx))).1
  linarith

theorem succ_eval_smallestRoot_neg {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) :
    (F.poly (k + 1)).eval (smallestRoot F.poly k) < 0 := by
  let r1 : ℝ := smallestRoot F.poly k
  obtain ⟨δ, hδpos, hpos⟩ := F.exists_cd_sum_pos_near hk.le r1
  let x : ℝ := r1 - δ / 2
  have hx_lt : x < r1 := by dsimp only [x]; linarith
  have hf_x_pos := hpos x (by
    rw [show x - r1 = -(δ / 2) by dsimp only [x]; ring, abs_neg, abs_of_pos (half_pos hδpos)]
    linarith)
  have hcd := F.christoffel_darboux hk x r1
  rw [F.eval_smallestRoot_eq_zero hk1 hk.le, mul_zero, zero_sub] at hcd
  have hfac_pos : 0 < (-F.a k) * F.dualWeight k * (F.poly k).eval x :=
    mul_pos (mul_pos (neg_pos.mpr (F.a_neg k hk)) (F.dualWeight_pos k hk.le))
      (F.eval_pos_of_lt_smallestRoot hk1 hk.le hx_lt)
  have hrhs_pos := mul_pos (sub_pos.mpr hx_lt) hf_x_pos
  have hlhs : ((-F.a k) * F.dualWeight k * (F.poly k).eval x) * (-(F.poly (k + 1)).eval r1) =
      (r1 - x) * ∑ j ∈ range (k + 1), F.dualWeight j * (F.poly j).eval x * (F.poly j).eval r1 := by
    rw [← hcd]; ring
  have hneg : 0 < -(F.poly (k + 1)).eval r1 :=
    pos_of_mul_pos_right (hlhs.symm ▸ hrhs_pos) hfac_pos.le
  linarith

theorem smallestRoot_succ_lt {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) :
    smallestRoot F.poly (k + 1) < smallestRoot F.poly k := by
  let r1 : ℝ := smallestRoot F.poly k
  have hr1_pos := (F.smallestRoot_mem_Ioo hk1 hk.le).1
  have h0pos := F.eval_zero_pos (k + 1) hk
  have hr1_neg := F.succ_eval_smallestRoot_neg hk1 hk
  obtain ⟨c, hcI, hc0⟩ :=
    intermediate_value_Icc' hr1_pos.le (Polynomial.continuous (F.poly (k + 1))).continuousOn
      ⟨hr1_neg.le, h0pos.le⟩
  have hcr1 : c < r1 := lt_of_le_of_ne hcI.2 (fun h => by rw [h] at hc0; linarith)
  exact (F.smallestRoot_le_of_isRoot (Nat.succ_pos k) hk hc0).trans_lt hcr1

theorem smallestRoot_anti {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ N) :
    smallestRoot F.poly k ≤ smallestRoot F.poly j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hjm ih =>
    exact (F.smallestRoot_succ_lt (hj1.trans hjm) hk).le.trans (ih (Nat.le_of_succ_le hk))

private theorem cd_sign_near_root {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N)
    {u : ℝ} (hu_lt : u < smallestRoot F.poly k) (hu_root : (F.poly (k + 1)).eval u = 0) :
    ∃ δ > 0, ∀ δ' : ℝ, 0 < δ' → δ' < δ →
      0 < (F.poly (k + 1)).eval (u - δ') ∧ (F.poly (k + 1)).eval (u + δ') < 0 := by
  obtain ⟨δ, hδpos, hg_pos⟩ := F.exists_cd_sum_pos_near hk.le u
  refine ⟨δ, hδpos, fun δ' hδ'pos hδ'lt => ?_⟩
  have hfac_pos : 0 < (-F.a k) * F.dualWeight k * (F.poly k).eval u :=
    mul_pos (mul_pos (neg_pos.mpr (F.a_neg k hk)) (F.dualWeight_pos k hk.le))
      (F.eval_pos_of_lt_smallestRoot hk1 hk.le hu_lt)
  have heq : ∀ x : ℝ,
      ((-F.a k) * F.dualWeight k * (F.poly k).eval u) * (F.poly (k + 1)).eval x =
        (u - x) * ∑ j ∈ range (k + 1),
          F.dualWeight j * (F.poly j).eval x * (F.poly j).eval u := fun x => by
    have hcd := F.christoffel_darboux hk x u
    rw [hu_root, mul_zero, sub_zero] at hcd
    rw [← hcd]; ring
  refine ⟨?_, ?_⟩
  · have hgx := hg_pos (u - δ') (by
      rw [show (u - δ') - u = -δ' by ring, abs_neg, abs_of_pos hδ'pos]; exact hδ'lt)
    have hrhs := mul_pos (show 0 < u - (u - δ') by linarith) hgx
    rw [← heq (u - δ')] at hrhs
    exact pos_of_mul_pos_right hrhs hfac_pos.le
  · have hgx := hg_pos (u + δ') (by
      rw [show (u + δ') - u = δ' by ring, abs_of_pos hδ'pos]; exact hδ'lt)
    have hrhs := mul_neg_of_neg_of_pos (show u - (u + δ') < 0 by linarith) hgx
    rw [← heq (u + δ')] at hrhs
    linarith [neg_of_mul_neg_right hrhs hfac_pos.le]

theorem eval_neg_of_mem_Ioo_smallestRoot {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) {x : ℝ}
    (hx : x ∈ Set.Ioo (smallestRoot F.poly (k + 1)) (smallestRoot F.poly k)) :
    (F.poly (k + 1)).eval x < 0 := by
  let r2 := smallestRoot F.poly (k + 1)
  let r1 := smallestRoot F.poly k
  have hr21 : r2 < r1 := F.smallestRoot_succ_lt hk1 hk
  let between : Finset ℝ := (F.poly (k + 1)).roots.toFinset.filter (fun v => r2 < v ∧ v < r1)
  have hbetween_empty : between = ∅ := by
    by_contra hne
    have hne' : between.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
    let v := between.min' hne'
    have hv_mem := min'_mem between hne'
    have hvr2 : r2 < v := (mem_filter.mp hv_mem).2.1
    have hvr1 : v < r1 := (mem_filter.mp hv_mem).2.2
    have hv_root : (F.poly (k + 1)).eval v = 0 :=
      (mem_roots (F.poly_ne_zero hk)).mp (Multiset.mem_toFinset.mp (mem_filter.mp hv_mem).1)
    have hr2_root : (F.poly (k + 1)).eval r2 = 0 := F.eval_smallestRoot_eq_zero (Nat.succ_pos k) hk
    obtain ⟨δ1, hδ1pos, hδ1⟩ := F.cd_sign_near_root hk1 hk hr21 hr2_root
    obtain ⟨δ2, hδ2pos, hδ2⟩ := F.cd_sign_near_root hk1 hk hvr1 hv_root
    let ε := min ((v - r2) / 3) (min (δ1 / 2) (δ2 / 2))
    have hεpos : 0 < ε := lt_min (by linarith) (lt_min (half_pos hδ1pos) (half_pos hδ2pos))
    have hε1 : ε < δ1 :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ1pos))
    have hε2 : ε < δ2 :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ2pos))
    have hab : r2 + ε ≤ v - ε := by linarith [min_le_left ((v - r2) / 3) (min (δ1 / 2) (δ2 / 2))]
    obtain ⟨c, hcI, hc0⟩ :=
      intermediate_value_Icc hab (Polynomial.continuous (F.poly (k + 1))).continuousOn
        ⟨(hδ1 ε hεpos hε1).2.le, (hδ2 ε hεpos hε2).1.le⟩
    have hc_root : c ∈ between :=
      mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots (F.poly_ne_zero hk)).mpr hc0),
        by linarith [hcI.1], by linarith [hcI.2, hvr1]⟩
    exact (not_le_of_gt (lt_of_le_of_lt hcI.2 (by linarith))) (min'_le between c hc_root)
  have hx_ne : (F.poly (k + 1)).eval x ≠ 0 := fun hx0 => by
    have hmem : x ∈ between := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      ((mem_roots (F.poly_ne_zero hk)).mpr hx0), hx.1, hx.2⟩
    rw [hbetween_empty] at hmem
    exact notMem_empty x hmem
  by_contra hnonneg
  have hx_pos : 0 < (F.poly (k + 1)).eval x := lt_of_le_of_ne (le_of_not_gt hnonneg) hx_ne.symm
  have hr1_neg := F.succ_eval_smallestRoot_neg hk1 hk
  obtain ⟨c, hcI, hc0⟩ :=
    intermediate_value_Icc' hx.2.le (Polynomial.continuous (F.poly (k + 1))).continuousOn
      ⟨hr1_neg.le, hx_pos.le⟩
  have hc_lt_r1 : c < r1 := lt_of_le_of_ne hcI.2 (fun h => by rw [h] at hc0; linarith)
  have hmem : c ∈ between := mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (F.poly_ne_zero hk)).mpr hc0), hx.1.trans_le hcI.1, hc_lt_r1⟩
  rw [hbetween_empty] at hmem
  exact notMem_empty c hmem

/-- If `(F.poly j).eval 1 ≥ 0` for all `1 ≤ j ≤ k` (`1 ≤ k ≤ N`), then `1 ≤ r₁(k)`. -/
theorem one_le_smallestRoot_of_eval_one_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N)
    (heval1 : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ (F.poly j).eval 1) :
    1 ≤ smallestRoot F.poly k := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    have hrec := F.three_term_zero hk
    have h1x := congrArg (eval (1 : ℝ)) hrec
    have hr1 := congrArg (eval (smallestRoot F.poly 1)) hrec
    simp only [eval_mul, eval_X, eval_add, eval_C, F.poly_zero, mul_one] at h1x hr1
    rw [F.eval_smallestRoot_eq_zero le_rfl hk, mul_zero, zero_add] at hr1
    have hA : F.a 0 < 0 := F.a_neg 0 hk
    have he1 : 0 ≤ (F.poly 1).eval 1 := heval1 1 le_rfl le_rfl
    nlinarith
  | succ j hj1 ih =>
    have hj_le := ih (Nat.le_of_succ_le hk) fun m hm1 hmj =>
      heval1 m hm1 (hmj.trans (Nat.le_succ j))
    have he1 := heval1 (j + 1) (Nat.succ_pos j) le_rfl
    by_contra hlt
    have hlt1 : smallestRoot F.poly (j + 1) < 1 := lt_of_not_ge hlt
    rcases hj_le.eq_or_lt with heq | hgt
    · have hneg := F.succ_eval_smallestRoot_neg hj1 hk
      rw [← heq] at hneg
      linarith
    · have hneg := F.eval_neg_of_mem_Ioo_smallestRoot hj1 hk ⟨hlt1, hgt⟩
      linarith

private theorem dualWeight_sqrt_a {k : ℕ} (hk : k < N) :
    Real.sqrt (F.dualWeight (k + 1)) * (-Real.sqrt (F.a k * F.c (k + 1))) =
      Real.sqrt (F.dualWeight k) * F.a k := by
  have hm0 := (F.dualWeight_pos k hk.le).le
  have hm1 := (F.dualWeight_pos (k + 1) hk).le
  have hrad : F.dualWeight (k + 1) * (F.a k * F.c (k + 1)) = F.dualWeight k * (F.a k) ^ 2 := by
    calc F.dualWeight (k + 1) * (F.a k * F.c (k + 1))
        = (F.dualWeight (k + 1) * F.c (k + 1)) * F.a k := by ring
      _ = (F.dualWeight k * F.a k) * F.a k := by rw [F.dualWeight_mul_c k hk]
      _ = F.dualWeight k * (F.a k) ^ 2 := by ring
  rw [mul_neg, ← Real.sqrt_mul hm1, hrad, Real.sqrt_mul hm0, Real.sqrt_sq_eq_abs,
    abs_of_neg (F.a_neg k hk)]
  ring

private theorem dualWeight_sqrt_c {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    Real.sqrt (F.dualWeight (k - 1)) * (-Real.sqrt (F.a (k - 1) * F.c k)) =
      Real.sqrt (F.dualWeight k) * F.c k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm0 := (F.dualWeight_pos m (by omega)).le
  have hm1 := (F.dualWeight_pos (m + 1) hk).le
  have hrad : F.dualWeight m * (F.a m * F.c (m + 1)) =
      F.dualWeight (m + 1) * (F.c (m + 1)) ^ 2 := by
    calc F.dualWeight m * (F.a m * F.c (m + 1))
        = (F.dualWeight m * F.a m) * F.c (m + 1) := by ring
      _ = (F.dualWeight (m + 1) * F.c (m + 1)) * F.c (m + 1) := by
          rw [F.dualWeight_mul_c m hk]
      _ = F.dualWeight (m + 1) * (F.c (m + 1)) ^ 2 := by ring
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_neg, ← Real.sqrt_mul hm0, hrad,
    Real.sqrt_mul hm1, Real.sqrt_sq_eq_abs, abs_of_neg (F.c_neg (m + 1) (Nat.succ_pos m) hk)]
  ring

/-- Symmetrized off-diagonal Jacobi entry `-√(a_m c_{m+1})`. -/
private noncomputable def jacobiOff (m : ℕ) : ℝ :=
  -Real.sqrt (F.a m * F.c (m + 1))

/-- Leading `t × t` symmetric tridiagonal Jacobi matrix of `F`. -/
private noncomputable def jacobiMatrix (t : ℕ) : Matrix (Fin t) (Fin t) ℝ :=
  Cslib.ForMathlib.Matrix.tridiagonal F.jacobiOff F.b F.jacobiOff t

private theorem dotProduct_jacobiMatrix_mulVec (t : ℕ) (u : ℕ → ℝ) :
    dotProduct (fun i : Fin t => u i.val)
        ((F.jacobiMatrix t).mulVec fun i : Fin t => u i.val) =
      ∑ j ∈ range t, F.b j * (u j) ^ 2 -
        2 * ∑ j ∈ range (t - 1), Real.sqrt (F.a j * F.c (j + 1)) * (u j * u (j + 1)) := by
  rw [jacobiMatrix, Cslib.ForMathlib.Matrix.dotProduct_tridiagonal_mulVec]
  simp only [jacobiOff, neg_mul, add_mul, sum_add_distrib, sum_neg_distrib]
  ring

/-- Orthonormal Christoffel–Darboux eigenbasis matrix associated with the roots `ρ : Fin t → ℝ`
of `F.poly t`. -/
private noncomputable def eigenbasisMatrix {t : ℕ} (ρ : Fin t → ℝ) : Matrix (Fin t) (Fin t) ℝ :=
  fun i j =>
    Real.sqrt (F.dualWeight j.val) * (F.poly j.val).eval (ρ i) /
      Real.sqrt (∑ k ∈ range t, F.dualWeight k * ((F.poly k).eval (ρ i)) ^ 2)

private theorem eigenbasisMatrix_mul_transpose {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ N)
    {ρ : Fin t → ℝ} (hρ_inj : Function.Injective ρ)
    (hρ_root : ∀ i : Fin t, (F.poly t).eval (ρ i) = 0) :
    F.eigenbasisMatrix ρ * Matrix.transpose (F.eigenbasisMatrix ρ) = 1 := by
  let D : Fin t → ℝ := fun i => ∑ k ∈ range t, F.dualWeight k * ((F.poly k).eval (ρ i)) ^ 2
  have hD_pos : ∀ i : Fin t, 0 < D i := fun i => by
    have h1 := F.cd_sum_at_pos (k := t - 1) (by omega) (ρ i)
    have htr : range ((t - 1) + 1) = range t := by
      congr 1
      omega
    rw [htr] at h1
    exact lt_of_lt_of_le zero_lt_one h1
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have htr_apply : ∀ x : Fin t,
      (Matrix.transpose (F.eigenbasisMatrix ρ)) x i₂ = F.eigenbasisMatrix ρ i₂ x := fun _ => rfl
  simp_rw [htr_apply]
  dsimp only [eigenbasisMatrix]
  have hsum_range :
      ∑ x : Fin t,
          (Real.sqrt (F.dualWeight x.val) * (F.poly x.val).eval (ρ i₁) / Real.sqrt (D i₁)) *
            (Real.sqrt (F.dualWeight x.val) * (F.poly x.val).eval (ρ i₂) / Real.sqrt (D i₂)) =
        (Real.sqrt (D i₁) * Real.sqrt (D i₂))⁻¹ *
          ∑ k ∈ range t, F.dualWeight k * (F.poly k).eval (ρ i₁) * (F.poly k).eval (ρ i₂) := by
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      (Real.sqrt (F.dualWeight k) * (F.poly k).eval (ρ i₁) / Real.sqrt (D i₁)) *
        (Real.sqrt (F.dualWeight k) * (F.poly k).eval (ρ i₂) / Real.sqrt (D i₂))), mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hmk := (F.dualWeight_pos k (by have := mem_range.mp hk; omega)).le
    calc (Real.sqrt (F.dualWeight k) * (F.poly k).eval (ρ i₁) / Real.sqrt (D i₁)) *
          (Real.sqrt (F.dualWeight k) * (F.poly k).eval (ρ i₂) / Real.sqrt (D i₂))
        = (Real.sqrt (D i₁) * Real.sqrt (D i₂))⁻¹ *
            ((Real.sqrt (F.dualWeight k) * Real.sqrt (F.dualWeight k)) *
              (F.poly k).eval (ρ i₁) * (F.poly k).eval (ρ i₂)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hmk]
  change (∑ x : Fin t,
      (Real.sqrt (F.dualWeight x.val) * (F.poly x.val).eval (ρ i₁) / Real.sqrt (D i₁)) *
        (Real.sqrt (F.dualWeight x.val) * (F.poly x.val).eval (ρ i₂) / Real.sqrt (D i₂))) = _
  rw [hsum_range]
  split_ifs with heq
  · subst heq
    have hsum_D : ∑ k ∈ range t,
        F.dualWeight k * (F.poly k).eval (ρ i₁) * (F.poly k).eval (ρ i₁) = D i₁ :=
      sum_congr rfl fun _ _ => by ring
    rw [hsum_D, Real.mul_self_sqrt (hD_pos i₁).le, inv_mul_cancel₀ (hD_pos i₁).ne']
  · have hne_val : ρ i₂ - ρ i₁ ≠ 0 := sub_ne_zero.mpr (fun h => heq (hρ_inj h).symm)
    have hcd := F.christoffel_darboux (t := t - 1) (by omega) (ρ i₁) (ρ i₂)
    have ht_eq : (t - 1) + 1 = t := by omega
    rw [ht_eq, hρ_root i₁, hρ_root i₂] at hcd
    simp only [mul_zero, zero_mul, sub_zero] at hcd
    rw [eq_zero_of_ne_zero_of_mul_left_eq_zero hne_val hcd.symm, mul_zero]

private theorem eigenbasisMatrix_mul_jacobiMatrix {t : ℕ} (ht : t ≤ N) {ρ : Fin t → ℝ}
    (hρ_root : ∀ i : Fin t, (F.poly t).eval (ρ i) = 0) (i k : Fin t) :
    (F.eigenbasisMatrix ρ * F.jacobiMatrix t) i k = ρ i * F.eigenbasisMatrix ρ i k := by
  let D : ℝ := ∑ m ∈ range t, F.dualWeight m * ((F.poly m).eval (ρ i)) ^ 2
  rw [Matrix.mul_apply]
  dsimp only [eigenbasisMatrix]
  suffices hsum : ∑ j : Fin t, Real.sqrt (F.dualWeight j.val) * (F.poly j.val).eval (ρ i) *
        F.jacobiMatrix t j k =
      Real.sqrt (F.dualWeight k.val) * (ρ i * (F.poly k.val).eval (ρ i)) by
    calc ∑ j : Fin t, Real.sqrt (F.dualWeight j.val) * (F.poly j.val).eval (ρ i) /
            Real.sqrt D * F.jacobiMatrix t j k
        = (Real.sqrt D)⁻¹ * ∑ j : Fin t, Real.sqrt (F.dualWeight j.val) *
            (F.poly j.val).eval (ρ i) * F.jacobiMatrix t j k := by
            rw [mul_sum]
            exact sum_congr rfl fun _ _ => by ring
      _ = ρ i * (Real.sqrt (F.dualWeight k.val) * (F.poly k.val).eval (ρ i) / Real.sqrt D) := by
            rw [hsum]; ring
  have hmv : ∑ j : Fin t, Real.sqrt (F.dualWeight j.val) * (F.poly j.val).eval (ρ i) *
        F.jacobiMatrix t j k =
      (F.jacobiMatrix t).mulVec
        (fun j : Fin t => Real.sqrt (F.dualWeight j.val) * (F.poly j.val).eval (ρ i)) k := by
    rw [← Matrix.vecMul_apply_eq_sum, ← Matrix.mulVec_transpose, jacobiMatrix,
      Cslib.ForMathlib.Matrix.isSymm_tridiagonal]
  rw [hmv, jacobiMatrix, Cslib.ForMathlib.Matrix.tridiagonal_mulVec
    (u := fun j => Real.sqrt (F.dualWeight j) * (F.poly j).eval (ρ i))]
  have hA_term : (if k.val + 1 < t then F.jacobiOff k.val * (Real.sqrt (F.dualWeight (k.val + 1)) *
        (F.poly (k.val + 1)).eval (ρ i)) else 0) =
      Real.sqrt (F.dualWeight k.val) * F.a k.val * (F.poly (k.val + 1)).eval (ρ i) := by
    split_ifs with hk1
    · rw [← mul_assoc, mul_comm (F.jacobiOff k.val)]
      dsimp only [jacobiOff]
      rw [F.dualWeight_sqrt_a (by omega)]
    · rw [show k.val + 1 = t by omega, hρ_root i, mul_zero]
  have hC_term : (if 0 < k.val then F.jacobiOff (k.val - 1) *
        (Real.sqrt (F.dualWeight (k.val - 1)) * (F.poly (k.val - 1)).eval (ρ i)) else 0) =
      if 0 < k.val then
        Real.sqrt (F.dualWeight k.val) * F.c k.val * (F.poly (k.val - 1)).eval (ρ i) else 0 := by
    split_ifs with hk0
    · rw [← mul_assoc, mul_comm (F.jacobiOff (k.val - 1))]
      dsimp only [jacobiOff]
      rw [show k.val - 1 + 1 = k.val by omega, F.dualWeight_sqrt_c hk0 (by omega)]
    · rfl
  rw [hA_term, hC_term]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · rw [ite_eq_right (by omega : ¬(0 < k.val)), add_zero, hk0]
    have hrec := congrArg (Polynomial.eval (ρ i)) (F.three_term_zero (by omega))
    simp only [eval_add, eval_mul, eval_X, eval_C] at hrec
    rw [hrec]
    ring
  · rw [ite_eq_left hkpos]
    have hrec := congrArg (Polynomial.eval (ρ i)) (F.three_term k.val hkpos (by omega))
    simp only [eval_add, eval_mul, eval_X, eval_C] at hrec
    rw [hrec]
    ring

/-- **Homogeneous Jacobi tridiagonal Rayleigh-quotient bound** for `smallestRoot F.poly t`:
for `1 ≤ t ≤ N` and any vector `u : ℕ → ℝ`,
`r₁(t) * ∑_{j < t} u_j² ≤ ∑_{j < t} b_j u_j² - 2 ∑_{j < t - 1} √(a_j c_{j+1}) u_j u_{j+1}`. -/
theorem rayleigh_bound {t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ N) (u : ℕ → ℝ) :
    smallestRoot F.poly t * ∑ k ∈ range t, (u k) ^ 2 ≤
      ∑ j ∈ range t, F.b j * (u j) ^ 2 -
        2 * ∑ j ∈ range (t - 1), Real.sqrt (F.a j * F.c (j + 1)) * (u j * u (j + 1)) := by
  let S : Finset ℝ := (F.poly t).roots.toFinset
  have hScard : S.card = t := by
    rw [Multiset.toFinset_card_of_nodup (F.nodup_roots ht), (F.roots_card_and_Ioo ht).1]
  let e : Fin t ≃ S := (finCongr hScard.symm).trans S.equivFin.symm
  let ρ : Fin t → ℝ := fun i => (e i).val
  have hρ_inj : Function.Injective ρ := fun i₁ i₂ h => e.injective (Subtype.ext h)
  have hρ_root : ∀ i : Fin t, (F.poly t).eval (ρ i) = 0 := fun i =>
    (mem_roots (F.poly_ne_zero ht)).mp (Multiset.mem_toFinset.mp (e i).property)
  have hρ_ge : ∀ i : Fin t, smallestRoot F.poly t ≤ ρ i := fun i =>
    F.smallestRoot_le_of_isRoot ht1 ht (hρ_root i)
  let V : Matrix (Fin t) (Fin t) ℝ := F.eigenbasisMatrix ρ
  let T : Matrix (Fin t) (Fin t) ℝ := F.jacobiMatrix t
  have hVtV : Matrix.transpose V * V = 1 :=
    _root_.mul_eq_one_comm.mp (F.eigenbasisMatrix_mul_transpose ht1 ht hρ_inj hρ_root)
  have hVT : ∀ i k : Fin t, (V * T) i k = ρ i * V i k :=
    F.eigenbasisMatrix_mul_jacobiMatrix ht hρ_root
  let v : Fin t → ℝ := fun i => u i.val
  let y : Fin t → ℝ := V.mulVec v
  have hy_norm : ∑ i : Fin t, (y i) ^ 2 = ∑ k ∈ range t, (u k) ^ 2 := by
    calc ∑ i : Fin t, (y i) ^ 2 = dotProduct (V.mulVec v) y := by simp only [dotProduct, sq, y]
      _ = dotProduct ((Matrix.transpose V).vecMul v) y := by rw [Matrix.vecMul_transpose]
      _ = dotProduct v ((Matrix.transpose V).mulVec y) :=
          (Matrix.dotProduct_mulVec v (Matrix.transpose V) y).symm
      _ = dotProduct v ((Matrix.transpose V * V).mulVec v) := by
          dsimp only [y]
          rw [Matrix.mulVec_mulVec]
      _ = ∑ i : Fin t, (v i) ^ 2 := by
          rw [hVtV, Matrix.one_mulVec]
          simp only [dotProduct, sq]
      _ = ∑ k ∈ range t, (u k) ^ 2 := Fin.sum_univ_eq_sum_range (fun k => (u k) ^ 2) t
  have hVTv : V.mulVec (T.mulVec v) = fun i => ρ i * y i := by
    rw [Matrix.mulVec_mulVec]
    ext i
    sum_ring [Matrix.mulVec, dotProduct, hVT, y]
  have hray_y : dotProduct v (T.mulVec v) = ∑ i : Fin t, ρ i * (y i) ^ 2 := by
    calc dotProduct v (T.mulVec v)
        = dotProduct v ((Matrix.transpose V * V * T).mulVec v) := by rw [hVtV, Matrix.one_mul]
      _ = dotProduct v ((Matrix.transpose V).mulVec (V.mulVec (T.mulVec v))) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct ((Matrix.transpose V).vecMul v) (V.mulVec (T.mulVec v)) :=
          Matrix.dotProduct_mulVec v (Matrix.transpose V) (V.mulVec (T.mulVec v))
      _ = dotProduct y (fun i => ρ i * y i) := by rw [Matrix.vecMul_transpose, hVTv]
      _ = ∑ i : Fin t, ρ i * (y i) ^ 2 := sum_congr rfl fun _ _ => by ring
  have hlo : smallestRoot F.poly t * ∑ k ∈ range t, (u k) ^ 2 ≤ dotProduct v (T.mulVec v) := by
    rw [hray_y, ← hy_norm, mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hρ_ge i) (sq_nonneg _)
  exact hlo.trans_eq (F.dotProduct_jacobiMatrix_mulVec t u)

end DiscreteThreeTermFamily

end Cslib.ThreeTermOrthogonal
