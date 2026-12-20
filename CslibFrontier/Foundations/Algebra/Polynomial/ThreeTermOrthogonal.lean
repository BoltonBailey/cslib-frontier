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
import CslibFrontier.Foundations.Algebra.Polynomial.RealRootSign
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Tridiagonal
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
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
theorem poly_ne_zero {k : ℕ} (hk : k ≤ N) : F.poly k ≠ 0 := fun h =>
  (F.eval_zero_pos k hk).ne' (by rw [h, eval_zero])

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
    have h0x := congrArg (eval x) (F.three_term_zero ht)
    have h0a := congrArg (eval a) (F.three_term_zero ht)
    simp only [F.dualWeight_zero, F.poly_zero, eval_one, eval_mul, eval_X, eval_add, eval_C,
      one_mul, mul_one, zero_add, sum_range_one] at h0x h0a ⊢
    linarith
  | succ k ih =>
    rw [sum_range_succ, mul_add, ← ih (by omega)]
    have hkx := congrArg (eval x) (F.three_term (k + 1) (Nat.succ_pos k) ht)
    have hka := congrArg (eval a) (F.three_term (k + 1) (Nat.succ_pos k) ht)
    simp only [eval_mul, eval_X, eval_add, eval_C, Nat.add_sub_cancel] at hkx hka
    linear_combination F.dualWeight (k + 1) * (F.poly (k + 1)).eval a * hkx -
      F.dualWeight (k + 1) * (F.poly (k + 1)).eval x * hka -
      ((F.poly (k + 1)).eval x * (F.poly k).eval a -
        (F.poly k).eval x * (F.poly (k + 1)).eval a) * F.dualWeight_mul_c k (by omega)

private theorem not_orth_mul_same_sign {k : ℕ} (hk : k ≤ N) {Q R : Polynomial ℝ}
    (hdeg : Q.natDegree < k) (hfac : F.poly k = Q * R)
    (hsign : ∀ i ≤ N, 0 ≤ R.eval 0 * R.eval (i : ℝ)) : False := by
  have hsum0 : ∑ i ∈ range (N + 1),
      F.weight i * (Q.eval (i : ℝ)) ^ 2 * (R.eval 0 * R.eval (i : ℝ)) = 0 := by
    calc _ = R.eval 0 * ∑ i ∈ range (N + 1),
          F.weight i * (F.poly k).eval (i : ℝ) * Q.eval (i : ℝ) := by sum_ring [hfac, eval_mul]
      _ = 0 := by rw [F.orth_poly hk hdeg, mul_zero]
  have h0_le := single_le_sum (fun i hi => mul_nonneg (mul_nonneg
      (F.weight_nonneg i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (sq_nonneg (Q.eval (i : ℝ))))
      (hsign i (Nat.lt_succ_iff.mp (mem_range.mp hi)))) (mem_range.mpr (Nat.succ_pos N))
  have h0_eq : F.weight 0 * (Q.eval 0) ^ 2 * (R.eval 0 * R.eval 0) =
      F.weight 0 * ((F.poly k).eval 0) ^ 2 := by
    rw [hfac, eval_mul]
    ring
  rw [Nat.cast_zero, h0_eq, hsum0] at h0_le
  exact h0_le.not_gt (mul_pos F.weight_zero_pos (sq_pos_of_pos (F.eval_zero_pos k hk)))

/-- For `k ≤ N`, `F.poly k` has exactly `k` real roots (counted with multiplicity), all strictly
inside `(0, N)`. -/
theorem roots_card_and_Ioo {k : ℕ} (hk : k ≤ N) :
    (F.poly k).roots.card = k ∧ ∀ r ∈ (F.poly k).roots, 0 < r ∧ r < (N : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [F.poly_zero]
  let T : Multiset ℝ := (F.poly k).roots.filter (fun r => 0 < r ∧ r < (N : ℝ))
  have hTle : T ≤ (F.poly k).roots := Multiset.filter_le _ _
  have hcard_le : (F.poly k).roots.card ≤ k := (card_roots' _).trans_eq (F.natDegree_poly k hk)
  have hTcard : T.card = k := by
    by_contra hne
    have hlt : T.card < k := lt_of_le_of_ne ((Multiset.card_le_card hTle).trans hcard_le) hne
    have hpk_ne := F.poly_ne_zero hk
    obtain ⟨R, hQR⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hpk_ne T).mpr hTle
    have hRne : R ≠ 0 := right_ne_zero_of_mul (hQR ▸ hpk_ne)
    have hroots_eq : (F.poly k).roots = T + R.roots := by
      rw [hQR, roots_mul (hQR ▸ hpk_ne), roots_multiset_prod_X_sub_C]
    refine F.not_orth_mul_same_sign hk ((natDegree_multiset_prod_X_sub_C_eq_card T).trans_lt hlt)
      hQR fun i hi => by_contra fun hneg => ?_
    have hlt0 : R.eval 0 * R.eval (i : ℝ) < 0 := lt_of_not_ge hneg
    have hi_pos : (0 : ℝ) < (i : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg i) fun h0 => by
      nlinarith [h0 ▸ hlt0]
    obtain ⟨c, hcI, hc0⟩ := Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hi_pos hlt0
    have hc := congrArg (Multiset.count c) hroots_eq
    rw [Multiset.count_add,
      Multiset.count_filter_of_pos ⟨hcI.1, hcI.2.trans_le (Nat.cast_le.mpr hi)⟩] at hc
    have hpos := Multiset.count_pos.mpr ((mem_roots hRne).mpr hc0)
    omega
  have hTeq : T = (F.poly k).roots := Multiset.eq_of_le_of_card_le hTle (by omega)
  refine ⟨hTeq ▸ hTcard, fun r hr => ?_⟩
  rw [← hTeq] at hr
  exact (Multiset.mem_filter.mp hr).2

/-- All `k` real roots of `F.poly k` (`k ≤ N`) are simple (distinct). -/
theorem nodup_roots {k : ℕ} (hk : k ≤ N) : (F.poly k).roots.Nodup := by
  by_contra hnd
  rw [Multiset.nodup_iff_count_le_one] at hnd
  push Not at hnd
  obtain ⟨r, hr_cnt⟩ := hnd
  have hcard := (F.roots_card_and_Ioo hk).1
  have hrmem : r ∈ (F.poly k).roots := Multiset.count_pos.mp (by omega)
  have hr_mem_erase : r ∈ (F.poly k).roots.erase r :=
    Multiset.count_pos.mp (Multiset.count_erase_self r (F.poly k).roots ▸ Nat.sub_pos_of_lt hr_cnt)
  let T' : Multiset ℝ := ((F.poly k).roots.erase r).erase r
  have hsplit : r ::ₘ r ::ₘ T' = (F.poly k).roots := by
    rw [Multiset.cons_erase hr_mem_erase, Multiset.cons_erase hrmem]
  have hT'card : T'.card + 2 = k := by
    simpa only [Multiset.card_cons, hcard] using congrArg Multiset.card hsplit
  have hfac : F.poly k = (T'.map fun a => X - C a).prod *
      ((X - C r) ^ 2 * C (F.poly k).leadingCoeff) := by
    have hprod :=
      C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans (F.natDegree_poly k hk).symm)
    rw [← hsplit, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
      at hprod
    linear_combination -hprod
  refine F.not_orth_mul_same_sign hk
    ((natDegree_multiset_prod_X_sub_C_eq_card T').trans_lt (by omega)) hfac fun i _ => ?_
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
  nlinarith [sq_nonneg ((0 - r) * ((i : ℝ) - r) * (F.poly k).leadingCoeff)]

private theorem roots_toFinset_nonempty {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    (F.poly k).roots.toFinset.Nonempty :=
  let ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp ((F.roots_card_and_Ioo hk).1.symm ▸ hk1)
  ⟨r, Multiset.mem_toFinset.mpr hr⟩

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
  have hneg : (F.poly k).eval x < 0 := lt_of_le_of_ne (le_of_not_gt hle) fun h =>
    (F.smallestRoot_le_of_isRoot hk1 hk h).not_gt hx
  rcases lt_trichotomy x 0 with hx0 | rfl | hx0
  · obtain ⟨c, hcI, hc0⟩ := Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hx0
      (mul_neg_of_neg_of_pos hneg (F.eval_zero_pos k hk))
    exact (F.smallestRoot_le_of_isRoot hk1 hk hc0).not_gt
      (hcI.2.trans (F.smallestRoot_mem_Ioo hk1 hk).1)
  · exact (F.eval_zero_pos k hk).not_gt hneg
  · obtain ⟨c, hcI, hc0⟩ := Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hx0
      (mul_neg_of_pos_of_neg (F.eval_zero_pos k hk) hneg)
    exact (F.smallestRoot_le_of_isRoot hk1 hk hc0).not_gt (hcI.2.trans hx)

private theorem cd_sum_at_pos {k : ℕ} (hk : k ≤ N) (u : ℝ) :
    1 ≤ ∑ j ∈ range (k + 1), F.dualWeight j * ((F.poly j).eval u) ^ 2 := by
  have h0 := single_le_sum (fun j hj =>
    mul_nonneg (F.dualWeight_pos j ((Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk)).le
      (sq_nonneg ((F.poly j).eval u)))
    (mem_range.mpr (Nat.succ_pos k))
  simpa [F.dualWeight_zero, F.poly_zero] using h0

private theorem exists_cd_sum_pos_near {k : ℕ} (hk : k ≤ N) (a : ℝ) :
    ∃ δ > 0, ∀ x : ℝ, |x - a| < δ →
      0 < ∑ j ∈ range (k + 1), F.dualWeight j * (F.poly j).eval x * (F.poly j).eval a := by
  have hcont : Continuous fun x : ℝ =>
      ∑ j ∈ range (k + 1), F.dualWeight j * (F.poly j).eval x * (F.poly j).eval a :=
    continuous_finsetSum _ fun j _ =>
      (continuous_const.mul (Polynomial.continuous (F.poly j))).mul continuous_const
  have hfa : 0 < ∑ j ∈ range (k + 1), F.dualWeight j * (F.poly j).eval a * (F.poly j).eval a :=
    zero_lt_one.trans_le (by simpa only [mul_assoc, sq] using F.cd_sum_at_pos hk a)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds hfa))
  exact ⟨δ, hδpos, fun x hx => hδ (by rwa [Real.dist_eq])⟩

theorem succ_eval_smallestRoot_neg {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) :
    (F.poly (k + 1)).eval (smallestRoot F.poly k) < 0 := by
  let r1 : ℝ := smallestRoot F.poly k
  obtain ⟨δ, hδpos, hpos⟩ := F.exists_cd_sum_pos_near hk.le r1
  have hcd := F.christoffel_darboux hk (r1 - δ / 2) r1
  rw [F.eval_smallestRoot_eq_zero hk1 hk.le, mul_zero, zero_sub] at hcd
  have hf := hpos (r1 - δ / 2) (by
    simpa only [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδpos)] using half_lt_self hδpos)
  have hfac : 0 < (-F.a k) * F.dualWeight k * (F.poly k).eval (r1 - δ / 2) :=
    mul_pos (mul_pos (neg_pos.mpr (F.a_neg k hk)) (F.dualWeight_pos k hk.le))
      (F.eval_pos_of_lt_smallestRoot hk1 hk.le (by linarith))
  have hrhs := mul_pos (half_pos hδpos) hf
  nlinarith

theorem smallestRoot_succ_lt {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) :
    smallestRoot F.poly (k + 1) < smallestRoot F.poly k := by
  obtain ⟨c, hcI, hc0⟩ := Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg
    (F.smallestRoot_mem_Ioo hk1 hk.le).1
    (mul_neg_of_pos_of_neg (F.eval_zero_pos (k + 1) hk) (F.succ_eval_smallestRoot_neg hk1 hk))
  exact (F.smallestRoot_le_of_isRoot (Nat.succ_pos k) hk hc0).trans_lt hcI.2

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
  have hfac : 0 < (-F.a k) * F.dualWeight k * (F.poly k).eval u :=
    mul_pos (mul_pos (neg_pos.mpr (F.a_neg k hk)) (F.dualWeight_pos k hk.le))
      (F.eval_pos_of_lt_smallestRoot hk1 hk.le hu_lt)
  have hcd (x : ℝ) : ((-F.a k) * F.dualWeight k * (F.poly k).eval u) * (F.poly (k + 1)).eval x =
      (u - x) * ∑ j ∈ range (k + 1),
        F.dualWeight j * (F.poly j).eval x * (F.poly j).eval u := by
    have h := F.christoffel_darboux hk x u
    rw [hu_root, mul_zero, sub_zero] at h
    linear_combination h
  have hm := hg_pos (u - δ') (by
    simpa only [sub_sub_cancel_left, abs_neg, abs_of_pos hδ'pos] using hδ'lt)
  have hp := hg_pos (u + δ') (by
    simpa only [add_sub_cancel_left, abs_of_pos hδ'pos] using hδ'lt)
  exact ⟨by nlinarith [hcd (u - δ'), mul_pos hδ'pos hm],
    by nlinarith [hcd (u + δ'), mul_pos hδ'pos hp]⟩

theorem eval_neg_of_mem_Ioo_smallestRoot {k : ℕ} (hk1 : 1 ≤ k) (hk : k < N) {x : ℝ}
    (hx : x ∈ Set.Ioo (smallestRoot F.poly (k + 1)) (smallestRoot F.poly k)) :
    (F.poly (k + 1)).eval x < 0 := by
  let r2 := smallestRoot F.poly (k + 1)
  let r1 := smallestRoot F.poly k
  have hno : ∀ w ∈ Set.Ioo r2 r1, (F.poly (k + 1)).eval w ≠ 0 := fun w hw hw0 => by
    let between := (F.poly (k + 1)).roots.toFinset.filter (fun v => r2 < v ∧ v < r1)
    have hmem (u : ℝ) : u ∈ between ↔ (F.poly (k + 1)).eval u = 0 ∧ r2 < u ∧ u < r1 := by
      simp only [between, mem_filter, Multiset.mem_toFinset, mem_roots (F.poly_ne_zero hk),
        IsRoot.def]
    have hne : between.Nonempty := ⟨w, (hmem w).mpr ⟨hw0, hw.1, hw.2⟩⟩
    let v := between.min' hne
    obtain ⟨hv_root, hvr2, hvr1⟩ := (hmem v).mp (min'_mem between hne)
    obtain ⟨δ1, hδ1pos, hδ1⟩ := F.cd_sign_near_root hk1 hk (F.smallestRoot_succ_lt hk1 hk)
      (F.eval_smallestRoot_eq_zero (Nat.succ_pos k) hk)
    obtain ⟨δ2, hδ2pos, hδ2⟩ := F.cd_sign_near_root hk1 hk hvr1 hv_root
    let ε := min ((v - r2) / 3) (min (δ1 / 2) (δ2 / 2))
    have hεpos : 0 < ε := lt_min (by linarith) (lt_min (half_pos hδ1pos) (half_pos hδ2pos))
    have hε1 : ε < δ1 :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ1pos))
    have hε2 : ε < δ2 :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ2pos))
    have hab : r2 + ε < v - ε := by linarith [min_le_left ((v - r2) / 3) (min (δ1 / 2) (δ2 / 2))]
    obtain ⟨c, hcI, hc0⟩ := Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hab
      (mul_neg_of_neg_of_pos (hδ1 ε hεpos hε1).2 (hδ2 ε hεpos hε2).1)
    have := min'_le between c ((hmem c).mpr ⟨hc0, by linarith [hcI.1], by linarith [hcI.2]⟩)
    linarith [hcI.2]
  by_contra hle
  have hx_pos : 0 < (F.poly (k + 1)).eval x := lt_of_le_of_ne (le_of_not_gt hle) (hno x hx).symm
  obtain ⟨c, hcI, hc0⟩ := Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg hx.2
    (mul_neg_of_pos_of_neg hx_pos (F.succ_eval_smallestRoot_neg hk1 hk))
  exact hno c ⟨hx.1.trans hcI.1, hcI.2⟩ hc0

/-- If `(F.poly j).eval 1 ≥ 0` for all `1 ≤ j ≤ k` (`1 ≤ k ≤ N`), then `1 ≤ r₁(k)`. -/
theorem one_le_smallestRoot_of_eval_one_nonneg {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N)
    (heval1 : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ (F.poly j).eval 1) :
    1 ≤ smallestRoot F.poly k := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    have h1x := congrArg (eval (1 : ℝ)) (F.three_term_zero hk)
    have hr1 := congrArg (eval (smallestRoot F.poly 1)) (F.three_term_zero hk)
    simp only [eval_mul, eval_X, eval_add, eval_C, F.poly_zero, mul_one,
      F.eval_smallestRoot_eq_zero le_rfl hk, mul_zero, zero_add] at h1x hr1
    nlinarith [F.a_neg 0 hk, heval1 1 le_rfl le_rfl]
  | succ j hj1 ih =>
    have hj_le := ih (Nat.le_of_succ_le hk) fun m hm1 hmj =>
      heval1 m hm1 (hmj.trans (Nat.le_succ j))
    have he1 := heval1 (j + 1) (Nat.succ_pos j) le_rfl
    by_contra hlt
    rcases hj_le.eq_or_lt with heq | hgt
    · linarith [heq ▸ F.succ_eval_smallestRoot_neg hj1 hk]
    · linarith [F.eval_neg_of_mem_Ioo_smallestRoot hj1 hk ⟨lt_of_not_ge hlt, hgt⟩]

private theorem dualWeight_sqrt_a {k : ℕ} (hk : k < N) :
    Real.sqrt (F.dualWeight (k + 1)) * (-Real.sqrt (F.a k * F.c (k + 1))) =
      Real.sqrt (F.dualWeight k) * F.a k := by
  have hrad : F.dualWeight (k + 1) * (F.a k * F.c (k + 1)) = F.dualWeight k * (F.a k) ^ 2 := by
    linear_combination F.a k * F.dualWeight_mul_c k hk
  rw [mul_neg, ← Real.sqrt_mul (F.dualWeight_pos (k + 1) hk).le, hrad,
    Real.sqrt_mul (F.dualWeight_pos k hk.le).le, Real.sqrt_sq_eq_abs,
    abs_of_neg (F.a_neg k hk), mul_neg, neg_neg]

private theorem dualWeight_sqrt_c {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    Real.sqrt (F.dualWeight (k - 1)) * (-Real.sqrt (F.a (k - 1) * F.c k)) =
      Real.sqrt (F.dualWeight k) * F.c k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hrad : F.dualWeight m * (F.a m * F.c (m + 1)) =
      F.dualWeight (m + 1) * (F.c (m + 1)) ^ 2 := by
    linear_combination -F.c (m + 1) * F.dualWeight_mul_c m hk
  rw [Nat.succ_sub_one, mul_neg, ← Real.sqrt_mul (F.dualWeight_pos m (by omega)).le, hrad,
    Real.sqrt_mul (F.dualWeight_pos (m + 1) hk).le, Real.sqrt_sq_eq_abs,
    abs_of_neg (F.c_neg (m + 1) (Nat.succ_pos m) hk), mul_neg, neg_neg]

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
  have hD_pos (i : Fin t) : 0 < D i := zero_lt_one.trans_le
    (by simpa only [Nat.sub_add_cancel ht1] using F.cd_sum_at_pos (k := t - 1) (by omega) (ρ i))
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, eigenbasisMatrix, div_mul_div_comm, ← sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    Real.sqrt (F.dualWeight k) * (F.poly k).eval (ρ i₁) *
      (Real.sqrt (F.dualWeight k) * (F.poly k).eval (ρ i₂))),
    sum_congr rfl (g := fun k => F.dualWeight k * (F.poly k).eval (ρ i₁) * (F.poly k).eval (ρ i₂))
      fun k hk => by
        conv_rhs =>
          rw [← Real.mul_self_sqrt (F.dualWeight_pos k ((mem_range.mp hk).le.trans ht)).le]
        ring]
  split_ifs with heq
  · subst heq
    rw [show ∑ k ∈ range t, F.dualWeight k * (F.poly k).eval (ρ i₁) * (F.poly k).eval (ρ i₁) =
        D i₁ from sum_congr rfl fun _ _ => by ring,
      Real.mul_self_sqrt (hD_pos i₁).le, div_self (hD_pos i₁).ne']
  · have hcd := F.christoffel_darboux (t := t - 1) (by omega) (ρ i₁) (ρ i₂)
    simp only [Nat.sub_add_cancel ht1, hρ_root, mul_zero, zero_mul, sub_zero] at hcd
    rw [eq_zero_of_ne_zero_of_mul_left_eq_zero
      (sub_ne_zero.mpr fun h => heq (hρ_inj h).symm) hcd.symm, zero_div]

private theorem eigenbasisMatrix_mul_jacobiMatrix {t : ℕ} (ht : t ≤ N) {ρ : Fin t → ℝ}
    (hρ_root : ∀ i : Fin t, (F.poly t).eval (ρ i) = 0) (i k : Fin t) :
    (F.eigenbasisMatrix ρ * F.jacobiMatrix t) i k = ρ i * F.eigenbasisMatrix ρ i k := by
  rw [Matrix.mul_apply]
  simp only [eigenbasisMatrix, div_mul_eq_mul_div, ← sum_div, ← mul_div_assoc]
  congr 1
  change Matrix.vecMul
      (fun j : Fin t => Real.sqrt (F.dualWeight j.val) * (F.poly j.val).eval (ρ i))
      (F.jacobiMatrix t) k = _
  rw [← Matrix.mulVec_transpose, jacobiMatrix, Cslib.ForMathlib.Matrix.isSymm_tridiagonal,
    Cslib.ForMathlib.Matrix.tridiagonal_mulVec
      (u := fun j => Real.sqrt (F.dualWeight j) * (F.poly j).eval (ρ i))]
  have hA : (if k.val + 1 < t then F.jacobiOff k.val * (Real.sqrt (F.dualWeight (k.val + 1)) *
        (F.poly (k.val + 1)).eval (ρ i)) else 0) =
      Real.sqrt (F.dualWeight k.val) * F.a k.val * (F.poly (k.val + 1)).eval (ρ i) := by
    split_ifs with hk1
    · rw [← mul_assoc, mul_comm (F.jacobiOff k.val), jacobiOff, F.dualWeight_sqrt_a (by omega)]
    · rw [show k.val + 1 = t by omega, hρ_root i, mul_zero]
  rw [hA]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · rw [ite_eq_right (by omega : ¬(0 < k.val)), add_zero, hk0]
    have hrec := congrArg (eval (ρ i)) (F.three_term_zero (by omega))
    simp only [eval_add, eval_mul, eval_X, eval_C] at hrec
    linear_combination -Real.sqrt (F.dualWeight 0) * hrec
  · rw [ite_eq_left hkpos, ← mul_assoc (F.jacobiOff _), mul_comm (F.jacobiOff _), jacobiOff,
      show k.val - 1 + 1 = k.val by omega, F.dualWeight_sqrt_c hkpos (by omega)]
    have hrec := congrArg (eval (ρ i)) (F.three_term k.val hkpos (by omega))
    simp only [eval_add, eval_mul, eval_X, eval_C] at hrec
    linear_combination -Real.sqrt (F.dualWeight k.val) * hrec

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
  have hρ_root (i : Fin t) : (F.poly t).eval (ρ i) = 0 :=
    (mem_roots (F.poly_ne_zero ht)).mp (Multiset.mem_toFinset.mp (e i).property)
  let V := F.eigenbasisMatrix ρ
  let T := F.jacobiMatrix t
  have hVtV : Matrix.transpose V * V = 1 := _root_.mul_eq_one_comm.mp
    (F.eigenbasisMatrix_mul_transpose ht1 ht (fun _ _ h => e.injective (Subtype.ext h)) hρ_root)
  let v : Fin t → ℝ := fun i => u i.val
  let y : Fin t → ℝ := V.mulVec v
  have hdot (w : Fin t → ℝ) : dotProduct y (V.mulVec w) = dotProduct v w := by
    dsimp only [y]
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hVtV,
      Matrix.one_mulVec]
  have hy_norm : ∑ i : Fin t, (y i) ^ 2 = ∑ k ∈ range t, (u k) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (u k) ^ 2) t]
    simpa only [dotProduct, sq] using hdot v
  have hVTv : V.mulVec (T.mulVec v) = fun i => ρ i * y i := by
    rw [Matrix.mulVec_mulVec]
    ext i
    sum_ring [Matrix.mulVec, dotProduct, V, T, F.eigenbasisMatrix_mul_jacobiMatrix ht hρ_root, y]
  rw [← F.dotProduct_jacobiMatrix_mulVec t u, ← hdot (T.mulVec v), hVTv, ← hy_norm, mul_sum]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (F.smallestRoot_le_of_isRoot ht1 ht (hρ_root i)) (sq_nonneg (y i))).trans_eq
    (sum_congr rfl fun _ _ => by ring)

end DiscreteThreeTermFamily

end Cslib.ThreeTermOrthogonal
