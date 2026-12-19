/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Foundations.Data.Code.MRRW2.Hahn
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.MRRW2.Scheme
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Topology.Algebra.Polynomial

/-!
# Hahn polynomial roots, Rayleigh bound, and finite-length MRRW2 bounds

Establishes the real-root, interlacing, and Jacobi tridiagonal Rayleigh-quotient window bounds for
normalized Hahn polynomials (`hahnSmallestRoot`, `hahn_rayleigh_bound`,
`hahnSmallestRoot_le_window`), proves the finite-length constant-weight and unrestricted binary
second MRRW bounds (`mrrw2_cw_card_le`, `mrrw2_code_card_le`)
[McElieceRodemichRumseyWelch1977], and provides computable rational Delsarte LP certificates
(`hahnDualValue`, `cw_card_le_of_hahnDualValue_nonpos`, `card_le_of_hahnDualValue_nonpos`)
[Delsarte1973].

## Main definitions

* `Cslib.Code.hahnSmallestRoot`: smallest real root of `hahnQNorm n w k`.
* `Cslib.Code.hahnDualValue`: computable rational evaluator for scaled degree-`m` normalized Hahn
  combinations at integer Johnson distances `i`.

## Main results

* `Cslib.Code.hahnSmallestRoot_succ_lt`, `Cslib.Code.one_le_hahnSmallestRoot_of`: strict
  interlacing and unit lower bound on smallest Hahn roots.
* `Cslib.Code.hahn_rayleigh_bound`, `Cslib.Code.hahnSmallestRoot_le_window`: Jacobi tridiagonal
  Rayleigh quotient and closed-form window upper bound.
* `Cslib.Code.mrrw2_cw_card_le`, `Cslib.Code.mrrw2_code_card_le`: finite-length MRRW2 bounds.
* `Cslib.Code.cw_card_le_of_hahnDualValue_nonpos`, `Cslib.Code.card_le_of_hahnDualValue_nonpos`:
  rational finite-certificate integer bounds.

## References

* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte--MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
-/

public section

namespace Cslib.Code

open Finset Polynomial

/-! ### Constant-weight sphere averaging -/

section ConstantWeightReduction

variable {ι : Type*} [Fintype ι]

/-- **Sphere averaging for binary codes**: for any `w ≤ |ι|`, there exists a translate `v` whose
weight-`w` Hamming sphere captures at least `|C| · C(|ι|, w) / 2 ^ |ι|` codewords of `C`. -/
theorem exists_card_mul_choose_le_pow_mul_filter_hammingDist_eq
    (C : Finset (ι → Bool)) (w : ℕ) :
    ∃ v : ι → Bool,
      C.card * (Fintype.card ι).choose w ≤
        2 ^ Fintype.card ι * (C.filter fun c => hammingDist c v = w).card := by
  classical
  have hsphere (c : ι → Bool) :
      #{v : ι → Bool | hammingDist c v = w} = (Fintype.card ι).choose w := by
    simpa [Fintype.card_bool] using
      card_filter_hammingDist_eq_choose_mul_pow (β := fun _ => Bool) (ι := ι) (q := 2)
        (fun _ => Fintype.card_bool) c w
  have hcount :
      ∑ v : ι → Bool, #{c ∈ C | hammingDist c v = w} = C.card * (Fintype.card ι).choose w := by
    simp only [card_filter]
    rw [sum_comm]
    simp_rw [← card_filter, hsphere, sum_const, smul_eq_mul]
  refine (exists_le_of_sum_le univ_nonempty
    (?_ : ∑ _v : ι → Bool, C.card * (Fintype.card ι).choose w ≤ _)).imp fun _ hv => hv.2
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul, ← mul_sum, hcount]

end ConstantWeightReduction

/-! ### Hahn polynomial roots and interlacing -/

section HahnRoots

/-- For `k ≤ w` and `2 * w ≤ n`, `hahnQNorm n w k` has exactly `k` roots counted with
multiplicity, all lying strictly in `(0, w)`. -/
theorem hahnQNorm_roots_card_and_Ioo {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).roots.card = k ∧
      ∀ r ∈ (hahnQNorm n w k).roots, 0 < r ∧ r < (w : ℝ) := by
  simpa only [hahnFamily_poly] using (hahnFamily hw).roots_card_and_Ioo hk

/-- All `k` roots of `hahnQNorm n w k` are simple whenever `k ≤ w` and `2 * w ≤ n`. -/
theorem nodup_hahnQNorm_roots {n w k : ℕ} (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).roots.Nodup := by
  simpa only [hahnFamily_poly] using (hahnFamily hw).nodup_roots hk

/-- The smallest root `r₁(k)` of `hahnQNorm n w k` (defaulting to `0` when the root set is
empty). -/
@[expose] noncomputable def hahnSmallestRoot (n w k : ℕ) : ℝ :=
  Cslib.ThreeTermOrthogonal.smallestRoot (hahnQNorm n w) k

/-- For `1 ≤ k ≤ w` and `2 * w ≤ n`, `hahnSmallestRoot n w k` belongs to the roots of
`hahnQNorm n w k`. -/
theorem hahnSmallestRoot_mem_roots {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w k ∈ (hahnQNorm n w k).roots := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using (hahnFamily hw).smallestRoot_mem_roots hk1 hk

/-- `hahnQNorm n w k` vanishes at `hahnSmallestRoot n w k` for `1 ≤ k ≤ w` and `2 * w ≤ n`. -/
theorem hahnSmallestRoot_eval_eq_zero {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    (hahnQNorm n w k).eval (hahnSmallestRoot n w k) = 0 := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).eval_smallestRoot_eq_zero hk1 hk

/-- `hahnSmallestRoot n w k` is strictly positive for `1 ≤ k ≤ w` and `2 * w ≤ n`. -/
theorem hahnSmallestRoot_pos {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    0 < hahnSmallestRoot n w k := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    ((hahnFamily hw).smallestRoot_mem_Ioo hk1 hk).1

/-- `hahnSmallestRoot n w k` is strictly less than `w` for `1 ≤ k ≤ w` and `2 * w ≤ n`. -/
theorem hahnSmallestRoot_lt {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w k < (w : ℝ) := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    ((hahnFamily hw).smallestRoot_mem_Ioo hk1 hk).2

/-- Every real root of `hahnQNorm n w k` is at least `hahnSmallestRoot n w k`. -/
theorem hahnSmallestRoot_le_of_isRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    {x : ℝ} (hx : (hahnQNorm n w k).eval x = 0) :
    hahnSmallestRoot n w k ≤ x := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).smallestRoot_le_of_isRoot hk1 hk (by simpa only [hahnFamily_poly] using hx)

/-- `hahnQNorm n w k` is strictly positive strictly to the left of `hahnSmallestRoot n w k`. -/
theorem hahnQNorm_pos_of_lt_smallestRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    {x : ℝ} (hx : x < hahnSmallestRoot n w k) :
    0 < (hahnQNorm n w k).eval x := by
  simpa only [hahnFamily_poly] using
    (hahnFamily hw).eval_pos_of_lt_smallestRoot hk1 hk
      (by simpa only [hahnFamily_poly, hahnSmallestRoot] using hx)

/-- `hahnQNorm n w (k + 1)` is strictly negative at `hahnSmallestRoot n w k`. -/
theorem hahnQNorm_succ_eval_smallestRoot_neg {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w (k + 1)).eval (hahnSmallestRoot n w k) < 0 := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).succ_eval_smallestRoot_neg hk1 hk

/-- Strict interlacing: `hahnSmallestRoot n w (k + 1) < hahnSmallestRoot n w k`. -/
theorem hahnSmallestRoot_succ_lt {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w) (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w (k + 1) < hahnSmallestRoot n w k := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using (hahnFamily hw).smallestRoot_succ_lt hk1 hk

/-- Monotonicity: `hahnSmallestRoot n w` is antitone on `[1, w]`. -/
theorem hahnSmallestRoot_anti {n w : ℕ} {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w k ≤ hahnSmallestRoot n w j := by
  simpa only [hahnFamily_poly, hahnSmallestRoot] using (hahnFamily hw).smallestRoot_anti hj1 hjk hk

/-- `hahnQNorm n w (k + 1)` is strictly negative on the open interval between consecutive smallest
roots. -/
theorem hahnQNorm_neg_of_mem_Ioo_smallestRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w)
    (hw : 2 * w ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (hahnSmallestRoot n w (k + 1)) (hahnSmallestRoot n w k)) :
    (hahnQNorm n w (k + 1)).eval x < 0 := by
  simpa only [hahnFamily_poly] using
    (hahnFamily hw).eval_neg_of_mem_Ioo_smallestRoot hk1 hk
      (by simpa only [hahnFamily_poly, hahnSmallestRoot] using hx)

/-- If `k * (n + 1 - k) ≤ w * (n - w)` (equivalently `(hahnQNorm n w k).eval 1 ≥ 0`), then all
roots of `hahnQNorm n w k` are at least `1`. -/
theorem one_le_hahnSmallestRoot_of {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    (hcond : k * (n + 1 - k) ≤ w * (n - w)) :
    1 ≤ hahnSmallestRoot n w k := by
  have heval1_nonneg : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ (hahnQNorm n w j).eval 1 := fun j hj1 hjk => by
    rw [hahnQNorm_eval_one (by omega) (by omega), sub_nonneg,
      div_le_one (mul_pos (by cast_linarith) (by cast_linarith))]
    have hcondR : (k : ℝ) * ((n : ℝ) + 1 - k) ≤ (w : ℝ) * ((n : ℝ) - w) := by
      have h : ((k * (n + 1 - k) : ℕ) : ℝ) ≤ ((w * (n - w) : ℕ) : ℝ) := by exact_mod_cast hcond
      rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n + 1),
        Nat.cast_sub (by omega : w ≤ n), Nat.cast_add, Nat.cast_one] at h
    nlinarith [mul_nonneg (by cast_linarith : (0 : ℝ) ≤ (k : ℝ) - j)
      (by cast_linarith : (0 : ℝ) ≤ (n : ℝ) + 1 - k - j)]
  simpa only [hahnFamily_poly, hahnSmallestRoot] using
    (hahnFamily hw).one_le_smallestRoot_of_eval_one_nonneg hk1 hk
      (by simpa only [hahnFamily_poly] using heval1_nonneg)

end HahnRoots

/-! ### Hahn Jacobi tridiagonal Rayleigh bound and closed-form window -/

section RayleighBound

/-- **Rayleigh quotient lower bound for `hahnSmallestRoot n w t`**: for every unit vector `u` on
`range t`, the Rayleigh quotient `uᵀ T_t u` of the symmetric Hahn Jacobi matrix `T_t` bounds
`hahnSmallestRoot n w t` from above. -/
theorem hahn_rayleigh_bound {n w t : ℕ} (ht1 : 1 ≤ t) (ht : t ≤ w) (hw : 2 * w ≤ n)
    (u : ℕ → ℝ) (hu : ∑ k ∈ range t, (u k) ^ 2 = 1) :
    hahnSmallestRoot n w t ≤
      ∑ j ∈ range t, hahnB n w j * (u j) ^ 2 -
        2 * ∑ j ∈ range (t - 1),
          Real.sqrt (hahnA n w j * hahnC n w (j + 1)) * (u j * u (j + 1)) := by
  simpa only [hahnFamily_poly, hahnFamily_a, hahnFamily_b, hahnFamily_c, hahnSmallestRoot, hu,
    mul_one] using (hahnFamily hw).rayleigh_bound ht1 ht u

private theorem hahnB_le_window_up {n w t k0 j : ℕ} (ht : t < w) (hw : 2 * w ≤ n)
    (hj_ge : k0 ≤ j) (hj_lt : j < t) :
    hahnB n w j ≤
      ((n : ℝ) + 1) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2 := by
  have _ : (0 : ℝ) < (n : ℝ) - 2 * t := by cast_linarith
  have _ : (0 : ℝ) ≤ (n : ℝ) + 1 - j := by cast_linarith
  have _ : (0 : ℝ) ≤ (w : ℝ) - k0 + 1 := by cast_linarith
  have _ : (0 : ℝ) ≤ (n : ℝ) - w - k0 + 1 := by cast_linarith
  have hA_le : -hahnA n w j ≤
      ((n : ℝ) + 1 - j) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2 := by
    rw [hahnA, neg_div, neg_neg, sq ((n : ℝ) - 2 * t)]
    gcongr <;> cast_linarith
  have hC_le : -hahnC n w j ≤
      (j : ℝ) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2 := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · rw [hahnC, ite_eq_right hjpos.ne', neg_div, neg_neg, sq ((n : ℝ) - 2 * t)]
      gcongr <;> cast_linarith
  rw [hahnB]
  exact (add_le_add hA_le hC_le).trans_eq (by ring)

private theorem hahnAC_ge_window_lo {n w t k0 j : ℕ} (ht : t < w) (hw : 2 * w ≤ n)
    (hj_ge : k0 ≤ j) (hj_lt : j < t - 1) :
    ((w : ℝ) - t) * ((n : ℝ) - w - t) * Real.sqrt (((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t)) /
        ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 2 ≤
      Real.sqrt (hahnA n w j * hahnC n w (j + 1)) := by
  have hjt : j + 2 ≤ t := by omega
  have _ : (0 : ℝ) ≤ (w : ℝ) - t := by cast_linarith
  have _ : (0 : ℝ) ≤ (n : ℝ) - w - t := by cast_linarith
  have _ : (0 : ℝ) ≤ (n : ℝ) + 1 - t := by cast_linarith
  have _ : (0 : ℝ) ≤ (n : ℝ) + 1 - j := by cast_linarith
  have _ : (0 : ℝ) < (n : ℝ) - 1 - 2 * j := by cast_linarith
  have _ : (0 : ℝ) < (n : ℝ) - 2 * j := by cast_linarith
  have _ : (0 : ℝ) < (n : ℝ) + 1 - 2 * j := by cast_linarith
  have _ : (0 : ℝ) < (n : ℝ) + 1 - 2 * k0 := by cast_linarith
  have hsq_le :
      (((w : ℝ) - t) * ((n : ℝ) - w - t) * Real.sqrt (((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t)) /
          ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 2) ^ 2 ≤ hahnA n w j * hahnC n w (j + 1) := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hahnA, hahnC,
      ite_eq_right (Nat.succ_ne_zero j), Nat.cast_succ, div_mul_div_comm,
      show (((n : ℝ) + 1 - 2 * k0) ^ 2) ^ 2 =
        ((n : ℝ) + 1 - 2 * k0) * ((n : ℝ) + 1 - 2 * k0) ^ 2 * ((n : ℝ) + 1 - 2 * k0) by ring,
      show (-(((n : ℝ) + 1 - j) * ((w : ℝ) - j) * ((n : ℝ) - w - j)) *
          -(((j : ℝ) + 1) * ((w : ℝ) - ((j : ℝ) + 1) + 1) * ((n : ℝ) - w - ((j : ℝ) + 1) + 1))) =
        ((w : ℝ) - j) ^ 2 * ((n : ℝ) - w - j) ^ 2 * (((j : ℝ) + 1) * ((n : ℝ) + 1 - j)) by ring,
      show (((n : ℝ) + 1 - 2 * j) * ((n : ℝ) - 2 * j)) *
          (((n : ℝ) + 2 - 2 * ((j : ℝ) + 1)) * ((n : ℝ) + 1 - 2 * ((j : ℝ) + 1))) =
        ((n : ℝ) + 1 - 2 * j) * ((n : ℝ) - 2 * j) ^ 2 * ((n : ℝ) - 1 - 2 * j) by ring]
    gcongr <;> cast_linarith
  exact (Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq_le)

/-- Closed-form window upper bound on `hahnSmallestRoot n w t` for any window `[t - m, t)` with
`1 ≤ m ≤ t < w` and `2 * w ≤ n`. -/
theorem hahnSmallestRoot_le_window {n w t m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ t) (ht : t < w)
    (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w t ≤
      ((n : ℝ) + 1) * ((w : ℝ) - ((t : ℝ) - m) + 1) * ((n : ℝ) - w - ((t : ℝ) - m) + 1) /
          ((n : ℝ) - 2 * t) ^ 2 -
        2 * (1 - 1 / (m : ℝ)) *
          (((w : ℝ) - t) * ((n : ℝ) - w - t) *
            Real.sqrt ((((t : ℝ) - m) + 1) * ((n : ℝ) + 1 - t)) /
              ((n : ℝ) + 1 - 2 * ((t : ℝ) - m)) ^ 2) := by
  let k0 : ℕ := t - m
  have hk0R : (k0 : ℝ) = (t : ℝ) - (m : ℝ) := Nat.cast_sub hm
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  let u : ℕ → ℝ := fun k => if k0 ≤ k ∧ k < t then 1 / Real.sqrt (m : ℝ) else 0
  have hflt : ∀ r : ℕ, (range r).filter (fun k => k0 ≤ k ∧ k < r) = Ico k0 r := fun r => by
    ext k
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  have hu_norm : ∑ k ∈ range t, (u k) ^ 2 = 1 := by
    have hterm : ∀ k : ℕ, (u k) ^ 2 = if k0 ≤ k ∧ k < t then 1 / (m : ℝ) else 0 := fun k => by
      dsimp only [u]
      split_ifs <;> simp [Real.sq_sqrt hmpos.le]
    simp_rw [hterm, ← sum_filter, hflt t, sum_const, Nat.card_Ico, show t - k0 = m by omega,
      nsmul_eq_mul]
    exact mul_one_div_cancel hmpos.ne'
  let B_up : ℝ :=
    ((n : ℝ) + 1) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2
  let ac_lo : ℝ :=
    ((w : ℝ) - t) * ((n : ℝ) - w - t) * Real.sqrt (((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t)) /
      ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 2
  have hdiag_up : ∑ j ∈ range t, hahnB n w j * (u j) ^ 2 ≤ B_up := by
    have hrew : ∀ j : ℕ, hahnB n w j * (u j) ^ 2 =
        if k0 ≤ j ∧ j < t then (1 / (m : ℝ)) * hahnB n w j else 0 := fun j => by
      dsimp only [u]
      split_ifs <;> simp [Real.sq_sqrt hmpos.le, mul_comm]
    simp_rw [hrew, ← sum_filter, hflt t, ← mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j hj => hahnB_le_window_up ht hw (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
      (by positivity)).trans_eq <| by
        rw [sum_const, Nat.card_Ico, show t - k0 = m by omega, nsmul_eq_mul, ← mul_assoc,
          one_div_mul_cancel hmpos.ne', one_mul]
  have hoff_lo : (1 - 1 / (m : ℝ)) * ac_lo ≤
      ∑ j ∈ range (t - 1), Real.sqrt (hahnA n w j * hahnC n w (j + 1)) * (u j * u (j + 1)) := by
    have hrew : ∀ j ∈ range (t - 1),
        Real.sqrt (hahnA n w j * hahnC n w (j + 1)) * (u j * u (j + 1)) =
          if k0 ≤ j ∧ j < t - 1 then
            (1 / (m : ℝ)) * Real.sqrt (hahnA n w j * hahnC n w (j + 1)) else 0 := fun j hj => by
      have hj_t1 : j < t - 1 := mem_range.mp hj
      dsimp only [u]
      by_cases hk0j : k0 ≤ j
      · rw [ite_eq_left ⟨hk0j, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_left ⟨hk0j, hj_t1⟩, one_div_mul_one_div, Real.mul_self_sqrt hmpos.le, mul_comm]
      · rw [ite_eq_right (fun h => hk0j h.1), zero_mul, mul_zero, ite_eq_right (fun h => hk0j h.1)]
    rw [sum_congr rfl hrew, ← sum_filter, hflt (t - 1), ← mul_sum,
      show (1 - 1 / (m : ℝ)) * ac_lo = (1 / (m : ℝ)) * (((m - 1 : ℕ) : ℝ) * ac_lo) by
        rw [Nat.cast_sub hm1, Nat.cast_one]
        field_simp [hmpos.ne']]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcard_Ico : m - 1 = (Ico k0 (t - 1)).card := by
      rw [Nat.card_Ico]
      omega
    rw [← nsmul_eq_mul, hcard_Ico, ← sum_const]
    exact sum_le_sum fun j hj => hahnAC_ge_window_lo ht hw (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  simpa only [hk0R, B_up, ac_lo, mul_assoc] using
    (hahn_rayleigh_bound (hm1.trans hm) ht.le hw u hu_norm).trans
      (sub_le_sub hdiag_up (mul_le_mul_of_nonneg_left hoff_lo zero_le_two))

end RayleighBound

/-! ### Finite-length second MRRW code size upper bounds -/

section FiniteMRRW2

private lemma neg_hahnA_mul_hahnMult_le {n w t : ℕ} (ht : t < w) (hw : 2 * w ≤ n) :
    (-hahnA n w t) * hahnMult n t ≤ (n : ℝ) * (n.choose t : ℝ) := by
  set d1 : ℝ := (n : ℝ) + 1 - 2 * (t : ℝ)
  set d2 : ℝ := (n : ℝ) - 2 * (t : ℝ)
  set n1t : ℝ := (n : ℝ) + 1 - (t : ℝ)
  have hd1 : 0 < d1 := by cast_linarith
  have hd2 : 0 < d2 := by cast_linarith
  have hn1t : 0 < n1t := by cast_linarith
  have hprod : (-hahnA n w t) * hahnMult n t =
      (n.choose t : ℝ) * (((w : ℝ) - t) * ((n : ℝ) - w - t) / d2) := by
    rw [hahnA, neg_div, neg_neg, hahnMult_eq_choose (by omega : t ≤ n)]
    change (n1t * ((w : ℝ) - t) * ((n : ℝ) - w - t) / (d1 * d2)) * (d1 / n1t * _) = _
    field_simp
  have hfrac_le : ((w : ℝ) - t) * ((n : ℝ) - w - t) / d2 ≤ (n : ℝ) :=
    (div_le_iff₀ hd2).mpr <|
      (mul_le_mul (by cast_linarith : (w : ℝ) - t ≤ d2) (by cast_linarith : (n : ℝ) - w - t ≤ n)
        (by cast_linarith) hd2.le).trans_eq (mul_comm _ _)
  rw [hprod, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left hfrac_le (Nat.cast_nonneg _)

private theorem exists_hahn_balance_point {n w t : ℕ} (ht1 : 1 ≤ t) (ht : t < w) (hw : 2 * w ≤ n)
    (hcond : (t + 1) * (n - t) ≤ w * (n - w)) :
    ∃ a : ℝ, 1 < a ∧ a < hahnSmallestRoot n w t ∧
      (hahnQNorm n w t).eval a + (hahnQNorm n w (t + 1)).eval a = 0 ∧
      ∀ k ≤ t, 0 < (hahnQNorm n w k).eval a := by
  have hr21 := hahnSmallestRoot_succ_lt ht1 ht hw
  have h1r2 : 1 ≤ hahnSmallestRoot n w (t + 1) :=
    one_le_hahnSmallestRoot_of (Nat.succ_pos t) ht hw
      (by rwa [show n + 1 - (t + 1) = n - t by omega])
  let G : Polynomial ℝ := hahnQNorm n w t + hahnQNorm n w (t + 1)
  have hf_r2_pos : 0 < G.eval (hahnSmallestRoot n w (t + 1)) := by
    simpa [G, hahnSmallestRoot_eval_eq_zero (Nat.succ_pos t) ht hw] using
      hahnQNorm_pos_of_lt_smallestRoot ht1 ht.le hw hr21
  have hf_r1_neg : G.eval (hahnSmallestRoot n w t) < 0 := by
    simpa [G, hahnSmallestRoot_eval_eq_zero ht1 ht.le hw] using
      hahnQNorm_succ_eval_smallestRoot_neg ht1 ht hw
  obtain ⟨a, haI, ha0⟩ := intermediate_value_Icc' hr21.le (Polynomial.continuous G).continuousOn
    ⟨hf_r1_neg.le, hf_r2_pos.le⟩
  have har2 : hahnSmallestRoot n w (t + 1) < a :=
    lt_of_le_of_ne haI.1 fun h => by linarith only [h ▸ ha0, hf_r2_pos]
  have har1 : a < hahnSmallestRoot n w t :=
    lt_of_le_of_ne haI.2 fun h => by linarith only [h ▸ ha0, hf_r1_neg]
  refine ⟨a, h1r2.trans_lt har2, har1, by simpa [G] using ha0, fun k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · exact hahnQNorm_pos_of_lt_smallestRoot hkpos (hk.trans ht.le) hw
      (har1.trans_le (hahnSmallestRoot_anti hkpos hk ht.le hw))

/-- **Finite-length constant-weight MRRW2 bound**: if `1 ≤ t < w`, `2 * w ≤ n`,
`(t + 1) * (n - t) ≤ w * (n - w)`, and every pair of distinct codewords in a constant-weight
code `C ⊆ BitString n` of weight `w` has Hamming distance at least `2 * hahnSmallestRoot n w t`,
then `C.card ≤ 4 * n * n.choose t`. -/
theorem mrrw2_cw_card_le {n w t : ℕ} (ht1 : 1 ≤ t) (ht : t < w) (hw : 2 * w ≤ n)
    (hcond : (t + 1) * (n - t) ≤ w * (n - w)) (C : Finset (Fin n → Bool))
    (hCw : ∀ x ∈ C, BitString.weight x = w)
    (hCd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * hahnSmallestRoot n w t ≤ (hammingDist x y : ℝ)) :
    (C.card : ℝ) ≤ 4 * (n : ℝ) * (n.choose t : ℝ) := by
  obtain ⟨a, ha1, har1, ha_sum0, hqa_pos⟩ := exists_hahn_balance_point ht1 ht hw hcond
  let g : ℕ → ℝ := fun k => (if k = t then 1 else 0) + (if k = t + 1 then 1 else 0)
  let r : ℕ → ℝ := fun k => if k ≤ t then hahnMult n k * (hahnQNorm n w k).eval a else 0
  let G : Polynomial ℝ := ∑ k ∈ range (w + 1), Polynomial.C (g k) * hahnQNorm n w k
  let Q : Polynomial ℝ := ∑ k ∈ range (w + 1), Polynomial.C (r k) * hahnQNorm n w k
  have hmt_pos : 0 < hahnMult n t := by grind
  have hc0_eq : ∑ k ∈ range (w + 1), g k * r k / hahnMult n k = (hahnQNorm n w t).eval a := by
    rw [sum_eq_single t]
    · simp [g, r, mul_div_cancel_left₀ _ hmt_pos.ne']
    · intro k _ hkt
      dsimp only [g, r]
      split_ifs <;> first | omega | simp
    · exact fun h => absurd (mem_range.mpr (by omega)) h
  have hG_eval : ∀ x : ℝ, G.eval x = (hahnQNorm n w t).eval x + (hahnQNorm n w (t + 1)).eval x :=
    fun x => by simp [G, g, add_mul, sum_add_distrib, show t < w + 1 by omega,
      show t + 1 < w + 1 by omega]
  have hCD_prod : ∀ x : ℝ,
      ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) * G.eval x =
        (a - x) * Q.eval x := fun x => by
    have hQ_eval : Q.eval x = ∑ k ∈ range (t + 1),
        hahnMult n k * (hahnQNorm n w k).eval x * (hahnQNorm n w k).eval a := by
      rw [eval_sum_hahnQNorm, ← sum_subset (range_mono (by omega : t + 1 ≤ w + 1))
        (fun k _ hk => by simp [r, mt (fun h => mem_range.mpr (Nat.lt_succ_of_le h)) hk])]
      exact sum_congr rfl fun k hk => by
        simp only [r, Nat.lt_succ_iff.mp (mem_range.mp hk), ↓reduceIte]
        ring
    rw [hG_eval, hQ_eval]
    linear_combination hahn_christoffel_darboux ht hw x a +
      (-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval x * ha_sum0
  have hGQ_nonpos : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (G * Q).eval ((hammingDist u v / 2 : ℕ) : ℝ) ≤ 0 := by
    intro u hu v hv huv
    have hx2 : 2 * ((hammingDist u v / 2 : ℕ) : ℝ) = (hammingDist u v : ℝ) := by
      have := hammingDist_eq_two_mul_sub_card_inter_supportEquiv (hCw u hu) (hCw v hv)
      exact_mod_cast (by omega : 2 * (hammingDist u v / 2) = hammingDist u v)
    set x : ℝ := ((hammingDist u v / 2 : ℕ) : ℝ)
    refine nonpos_of_mul_nonpos_right ?_
      (mul_pos (mul_pos (by grind : 0 < -hahnA n w t) hmt_pos) (hqa_pos t le_rfl))
    rw [eval_mul, show ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) *
        (G.eval x * Q.eval x) = (a - x) * (Q.eval x) ^ 2 by
      linear_combination Q.eval x * hCD_prod x]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hCd u hu v hv huv, har1]) (sq_nonneg _)
  have hlp := cw_bitstring_delsarte_lp_bound_prod hw C hCw
    (fun _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
    (fun k _ => by
      dsimp only [r]
      split_ifs with hkt
      · exact mul_nonneg (by grind) (hqa_pos k hkt).le
      · exact le_rfl)
    (hc0_eq ▸ hqa_pos t le_rfl) rfl rfl hGQ_nonpos
  have hG0 : G.eval 0 = 2 := by simp [hG_eval, one_add_one_eq_two]
  have h0 := by simpa [hG0] using hCD_prod 0
  rw [hG0, hc0_eq] at hlp
  have hdiv_eq : 2 * Q.eval 0 / (hahnQNorm n w t).eval a =
      4 * (-hahnA n w t) * hahnMult n t / a := by
    field_simp [(hqa_pos t le_rfl).ne', (zero_lt_one.trans ha1).ne']
    linear_combination -2 * h0
  exact ((hdiv_eq ▸ hlp).trans (div_le_self (mul_nonneg (mul_nonneg (by norm_num)
    (by grind : 0 ≤ -hahnA n w t)) hmt_pos.le) ha1.le)).trans
    (by linarith [neg_hahnA_mul_hahnMult_le ht hw])

private theorem exists_translated_shell {n : ℕ} (w : ℕ) (D : ℕ → Prop)
    (C : Finset (Fin n → Bool)) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D (hammingDist x y)) :
    ∃ S : Finset (Fin n → Bool), C.card * n.choose w ≤ 2 ^ n * S.card ∧
      (∀ x ∈ S, BitString.weight x = w) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D (hammingDist x y) := by
  obtain ⟨v, hv⟩ := exists_card_mul_choose_le_pow_mul_filter_hammingDist_eq C w
  simp only [Fintype.card_fin] at hv
  let F := C.filter fun c => hammingDist c v = w
  refine ⟨F.image (· + v), (card_image_of_injective F (add_left_injective v)).symm ▸ hv, ?_, ?_⟩
  · rintro _ hx
    rcases mem_image.mp hx with ⟨c, hc, rfl⟩
    rw [← BitString.hammingDist_eq_weight_add]
    exact (mem_filter.mp hc).2
  · rintro _ hx _ hy hxy
    rcases mem_image.mp hx with ⟨x, hx', rfl⟩
    rcases mem_image.mp hy with ⟨y, hy', rfl⟩
    have hdist : hammingDist (x + v) (y + v) = hammingDist x y :=
      hammingDist_comp (fun i b => b + v i) fun i => add_left_injective (v i)
    rw [hdist]
    exact hC x (mem_filter.mp hx').1 y (mem_filter.mp hy').1 fun h => hxy (congrArg (· + v) h)

/-- Computable rational value at the integer Johnson distance `i` of a scaled degree-`m`
normalized Hahn combination `∑ k ∈ range (m + 1), c k * q_k(i; n, w)`. The nonnegative integer
coefficients `c` clear denominators; under `m ≤ w` and `2 * w ≤ n` all denominators are positive
and the cast to `ℝ` equals `(∑ k ∈ range (m + 1), C (c k : ℝ) * hahnQNorm n w k).eval (i : ℝ)`. -/
@[expose] def hahnDualValue (n w m : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℚ :=
  ∑ k ∈ range (m + 1), (c k : ℚ) * ∑ j ∈ range (k + 1),
    (-1 : ℚ) ^ j * ((k.choose j : ℚ) * ((n + 1 - k).choose j : ℚ)) /
      ((w.choose j : ℚ) * ((n - w).choose j : ℚ)) * (i.choose j : ℚ)

/-- Original finite-certificate integer form of Delsarte's Johnson-scheme linear-programming bound
[Delsarte1973] for constant-weight binary codes of weight `w`: if `m ≤ w`, `2 * w ≤ n`, `0 < c 0`,
and `hahnDualValue n w m c i ≤ 0` on every positive integer Johnson distance `1 ≤ i ≤ w` with
`d ≤ 2 * i` (exact when `d` is odd because constant-weight Hamming distances are even), then
`S.card ≤ (∑ k ∈ range (m + 1), c k) / c 0`. -/
theorem cw_card_le_of_hahnDualValue_nonpos {n w m d : ℕ} (hm : m ≤ w) (hw : 2 * w ≤ n)
    (c : ℕ → ℕ) (hc : 0 < c 0)
    (hsign : ∀ i, 1 ≤ i → i ≤ w → d ≤ 2 * i → hahnDualValue n w m c i ≤ 0)
    (S : Finset (Fin n → Bool)) (hSw : ∀ x ∈ S, BitString.weight x = w)
    (hSd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y) :
    S.card ≤ (∑ k ∈ range (m + 1), c k) / c 0 := by
  let P := ∑ k ∈ range (m + 1), Polynomial.C (c k : ℝ) * hahnQNorm n w k
  have hP : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → P.eval ((hammingDist x y / 2 : ℕ) : ℝ) ≤ 0 := by
    intro x hx y hy hxy
    have hd : d ≤ hammingDist x y := hSd x hx y hy hxy
    have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy
    have hdist := hammingDist_eq_two_mul_sub_card_inter_supportEquiv (hSw x hx) (hSw y hy)
    have h := hsign (hammingDist x y / 2) (by omega) (by omega) (by omega)
    simpa only [P, eval_sum_hahnQNorm, hahnQNorm_eval_natCast, hahnDualValue, Rat.cast_zero,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).2 h
  have hb := cw_bitstring_delsarte_lp_bound hm hw S hSw (c := fun k => (c k : ℝ))
    (Nat.cast_pos.mpr hc) (fun _ _ => Nat.cast_nonneg _) rfl hP
  simp only [eval_sum_hahnQNorm, hahnQNorm_eval_zero, mul_one] at hb
  apply (Nat.le_div_iff_mul_le hc).2
  exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hc)).mp hb

/-- Original finite-certificate integer bound for arbitrary binary codes combining
`cw_card_le_of_hahnDualValue_nonpos` with sphere averaging
(`exists_card_mul_choose_le_pow_mul_filter_hammingDist_eq`). Only positive integer Johnson
distances `1 ≤ i ≤ w` with `d ≤ 2 * i` require a sign check, including when `d` is odd. The inner
integer division rounds down the size of the translated constant-weight shell before sphere
averaging. -/
theorem card_le_of_hahnDualValue_nonpos {n w m d : ℕ} (hm : m ≤ w) (hw : 2 * w ≤ n)
    (c : ℕ → ℕ) (hc : 0 < c 0)
    (hsign : ∀ i, 1 ≤ i → i ≤ w → d ≤ 2 * i → hahnDualValue n w m c i ≤ 0)
    (C : Finset (Fin n → Bool)) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    C.card ≤ 2 ^ n * ((∑ k ∈ range (m + 1), c k) / c 0) / n.choose w := by
  obtain ⟨S, hS, hSw, hSd⟩ := exists_translated_shell w (d ≤ ·) C hC
  refine (Nat.le_div_iff_mul_le (Nat.choose_pos (by omega))).2 (hS.trans ?_)
  exact Nat.mul_le_mul_left _ (cw_card_le_of_hahnDualValue_nonpos hm hw c hc hsign S hSw hSd)

-- Concrete regime witness (n = 9, d = 5, w = 4, m = 1): rounding the constant-weight shell bound
-- from 27/7 to 3 improves the averaged cap from 15 to 12. The certificate vanishes at i = 3 and
-- is negative at i = 4.
private example (C : Finset (Fin 9 → Bool))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y) : C.card ≤ 12 := by
  let c : ℕ → ℕ := fun k => if k = 0 then 7 else 20
  have hsign : ∀ i, 1 ≤ i → i ≤ 4 → 5 ≤ 2 * i → hahnDualValue 9 4 1 c i ≤ 0 := by
    intro i _ hi hd
    rcases show i = 3 ∨ i = 4 by omega with rfl | rfl <;>
    · simp only [hahnDualValue, c, sum_range_succ, sum_range_zero, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right]
      norm_num
  refine (card_le_of_hahnDualValue_nonpos (by decide : 1 ≤ 4) (by decide : 2 * 4 ≤ 9)
    c (by decide) hsign C hC).trans ?_
  simp only [c, sum_range_succ, sum_range_zero]
  decide

-- Higher-degree witness (n = 12, w = 6, m = 3, d = 6): certifies the exact constant-weight bound
-- A(12, 6, 6) ≤ 22 using degree-3 Hahn coefficients [1, 9, 10, 2] where degree 1 cannot certify
-- (q_1(3; 12, 6) = 0).
private example (S : Finset (Fin 12 → Bool)) (hSw : ∀ x ∈ S, BitString.weight x = 6)
    (hSd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 6 ≤ hammingDist x y) : S.card ≤ 22 := by
  let c : ℕ → ℕ := fun | 0 => 1 | 1 => 9 | 2 => 10 | 3 => 2 | _ => 0
  have hch : Nat.choose 11 2 = 55 ∧ Nat.choose 10 2 = 45 ∧ Nat.choose 10 3 = 120 ∧
      Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 4 2 = 6 ∧
      Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 := by decide
  have hsign : ∀ i, 1 ≤ i → i ≤ 6 → 6 ≤ 2 * i → hahnDualValue 12 6 3 c i ≤ 0 := by
    intro i _ hi hd
    rcases show i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega with rfl | rfl | rfl | rfl <;>
    · simp only [hahnDualValue, c, sum_range_succ, sum_range_zero, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
      norm_num [hch]
  refine (cw_card_le_of_hahnDualValue_nonpos (by decide : 3 ≤ 6) (by decide : 2 * 6 ≤ 12)
    c (by decide) hsign S hSw hSd).trans ?_
  simp only [c, sum_range_succ, sum_range_zero]
  decide

/-- **Finite-length general binary MRRW2 code size bound**: by translating onto a dense Hamming
sphere of weight `w`, any code `C ⊆ BitString n` of minimum distance at least
`2 * hahnSmallestRoot n w t` satisfies
`C.card * n.choose w ≤ 2 ^ n * (4 * n * n.choose t)`. -/
theorem mrrw2_code_card_le {n w t : ℕ} (ht1 : 1 ≤ t) (ht : t < w) (hw : 2 * w ≤ n)
    (hcond : (t + 1) * (n - t) ≤ w * (n - w)) (C : Finset (Fin n → Bool))
    (hCd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 * hahnSmallestRoot n w t ≤ (hammingDist x y : ℝ)) :
    (C.card : ℝ) * (n.choose w : ℝ) ≤ (2 : ℝ) ^ n * (4 * (n : ℝ) * (n.choose t : ℝ)) := by
  obtain ⟨S, hv, hSw, hSd⟩ := exists_translated_shell w
    (fun d => 2 * hahnSmallestRoot n w t ≤ (d : ℝ)) C hCd
  have hvR : (C.card : ℝ) * (n.choose w : ℝ) ≤ (2 : ℝ) ^ n * (S.card : ℝ) := by exact_mod_cast hv
  exact hvR.trans
    (mul_le_mul_of_nonneg_left (mrrw2_cw_card_le ht1 ht hw hcond S hSw hSd) (by positivity))

end FiniteMRRW2

end Cslib.Code
