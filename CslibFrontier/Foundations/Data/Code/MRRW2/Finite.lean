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
  refine (exists_le_of_sum_le univ_nonempty
    (?_ : ∑ _v : ι → Bool, C.card * (Fintype.card ι).choose w ≤ _)).imp fun _ hv => hv.2
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, smul_eq_mul, ← mul_sum]
  simp only [card_filter]
  rw [sum_comm]
  simp [card_filter_hammingDist_eq_choose_mul_pow (β := fun _ => Bool) (fun _ => Fintype.card_bool)]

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
  simpa [hahnSmallestRoot] using (hahnFamily hw).eval_smallestRoot_eq_zero hk1 hk

/-- `hahnSmallestRoot n w k` is strictly positive for `1 ≤ k ≤ w` and `2 * w ≤ n`. -/
theorem hahnSmallestRoot_pos {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    0 < hahnSmallestRoot n w k := by
  simpa [hahnSmallestRoot] using ((hahnFamily hw).smallestRoot_mem_Ioo hk1 hk).1

/-- `hahnSmallestRoot n w k` is strictly less than `w` for `1 ≤ k ≤ w` and `2 * w ≤ n`. -/
theorem hahnSmallestRoot_lt {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w k < (w : ℝ) := by
  simpa [hahnSmallestRoot] using ((hahnFamily hw).smallestRoot_mem_Ioo hk1 hk).2

/-- Every real root of `hahnQNorm n w k` is at least `hahnSmallestRoot n w k`. -/
theorem hahnSmallestRoot_le_of_isRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    {x : ℝ} (hx : (hahnQNorm n w k).eval x = 0) :
    hahnSmallestRoot n w k ≤ x := by
  simpa [hahnSmallestRoot] using
    (hahnFamily hw).smallestRoot_le_of_isRoot hk1 hk (by simpa using hx)

/-- `hahnQNorm n w k` is strictly positive strictly to the left of `hahnSmallestRoot n w k`. -/
theorem hahnQNorm_pos_of_lt_smallestRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    {x : ℝ} (hx : x < hahnSmallestRoot n w k) :
    0 < (hahnQNorm n w k).eval x := by
  simpa using (hahnFamily hw).eval_pos_of_lt_smallestRoot hk1 hk
    (by simpa [hahnSmallestRoot] using hx)

/-- `hahnQNorm n w (k + 1)` is strictly negative at `hahnSmallestRoot n w k`. -/
theorem hahnQNorm_succ_eval_smallestRoot_neg {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w)
    (hw : 2 * w ≤ n) :
    (hahnQNorm n w (k + 1)).eval (hahnSmallestRoot n w k) < 0 := by
  simpa [hahnSmallestRoot] using (hahnFamily hw).succ_eval_smallestRoot_neg hk1 hk

/-- Strict interlacing: `hahnSmallestRoot n w (k + 1) < hahnSmallestRoot n w k`. -/
theorem hahnSmallestRoot_succ_lt {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w) (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w (k + 1) < hahnSmallestRoot n w k := by
  simpa [hahnSmallestRoot] using (hahnFamily hw).smallestRoot_succ_lt hk1 hk

/-- Monotonicity: `hahnSmallestRoot n w` is antitone on `[1, w]`. -/
theorem hahnSmallestRoot_anti {n w : ℕ} {j k : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hk : k ≤ w)
    (hw : 2 * w ≤ n) :
    hahnSmallestRoot n w k ≤ hahnSmallestRoot n w j := by
  simpa [hahnSmallestRoot] using (hahnFamily hw).smallestRoot_anti hj1 hjk hk

/-- `hahnQNorm n w (k + 1)` is strictly negative on the open interval between consecutive smallest
roots. -/
theorem hahnQNorm_neg_of_mem_Ioo_smallestRoot {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k < w)
    (hw : 2 * w ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ioo (hahnSmallestRoot n w (k + 1)) (hahnSmallestRoot n w k)) :
    (hahnQNorm n w (k + 1)).eval x < 0 := by
  simpa using (hahnFamily hw).eval_neg_of_mem_Ioo_smallestRoot hk1 hk
    (by simpa [hahnSmallestRoot] using hx)

/-- If `k * (n + 1 - k) ≤ w * (n - w)` (equivalently `(hahnQNorm n w k).eval 1 ≥ 0`), then all
roots of `hahnQNorm n w k` are at least `1`. -/
theorem one_le_hahnSmallestRoot_of {n w k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ w) (hw : 2 * w ≤ n)
    (hcond : k * (n + 1 - k) ≤ w * (n - w)) :
    1 ≤ hahnSmallestRoot n w k := by
  simpa [hahnSmallestRoot] using
    (hahnFamily hw).one_le_smallestRoot_of_eval_one_nonneg hk1 hk fun j hj1 hjk => by
      rw [hahnFamily_poly, hahnQNorm_eval_one (by omega) (by omega), sub_nonneg,
        div_le_one (mul_pos (by cast_linarith) (by cast_linarith))]
      have : (k : ℝ) * ((n : ℝ) + 1 - k) ≤ (w : ℝ) * ((n : ℝ) - w) := by
        simpa [Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_sub (by omega : w ≤ n)] using
          (Nat.cast_le (α := ℝ)).mpr hcond
      cast_nlinarith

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
  simpa [hahnSmallestRoot, hu] using (hahnFamily hw).rayleigh_bound ht1 ht u

private theorem hahnB_le_window_up {n w t k0 j : ℕ} (ht : t < w) (hw : 2 * w ≤ n)
    (hj_ge : k0 ≤ j) (hj_lt : j < t) :
    hahnB n w j ≤
      ((n : ℝ) + 1) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2 := by
  have _ : (0 : ℝ) < (n : ℝ) - 2 * t := by cast_linarith
  have _ : (0 : ℝ) ≤ (w : ℝ) - k0 + 1 := by cast_linarith
  have _ : (0 : ℝ) ≤ (n : ℝ) - w - k0 + 1 := by cast_linarith
  have _ : (0 : ℝ) ≤ (n : ℝ) + 1 - j := by cast_linarith
  have hA : -hahnA n w j ≤
      ((n : ℝ) + 1 - j) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2 := by
    rw [hahnA, neg_div, neg_neg, sq ((n : ℝ) - 2 * t)]
    gcongr <;> cast_linarith
  have hC : -hahnC n w j ≤
      (j : ℝ) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2 := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · rw [hahnC, ite_eq_right hjpos.ne', neg_div, neg_neg, sq ((n : ℝ) - 2 * t)]
      gcongr <;> cast_linarith
  rw [hahnB]
  exact (add_le_add hA hC).trans_eq (by ring)

private theorem hahnAC_ge_window_lo {n w t k0 j : ℕ} (ht : t < w) (hw : 2 * w ≤ n)
    (hj_ge : k0 ≤ j) (hj_lt : j < t - 1) :
    ((w : ℝ) - t) * ((n : ℝ) - w - t) * Real.sqrt (((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t)) /
        ((n : ℝ) + 1 - 2 * (k0 : ℝ)) ^ 2 ≤
      Real.sqrt (hahnA n w j * hahnC n w (j + 1)) := by
  have _ : j + 2 ≤ t := by omega
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (by cast_linarith)),
    hahnA, hahnC, ite_eq_right (Nat.succ_ne_zero j), Nat.cast_succ, div_mul_div_comm,
    show (((n : ℝ) + 1 - 2 * k0) ^ 2) ^ 2 =
      (((n : ℝ) + 1 - 2 * k0) * ((n : ℝ) + 1 - 2 * k0)) *
        (((n : ℝ) + 1 - 2 * k0) * ((n : ℝ) + 1 - 2 * k0)) by ring,
    show (-(((n : ℝ) + 1 - j) * ((w : ℝ) - j) * ((n : ℝ) - w - j)) *
        -(((j : ℝ) + 1) * ((w : ℝ) - ((j : ℝ) + 1) + 1) * ((n : ℝ) - w - ((j : ℝ) + 1) + 1))) =
      ((w : ℝ) - j) ^ 2 * ((n : ℝ) - w - j) ^ 2 * (((j : ℝ) + 1) * ((n : ℝ) + 1 - j)) by ring]
  exact div_le_div₀ (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by positivity) (by cast_linarith)))
    (by gcongr <;> cast_nlinarith)
    (mul_pos (mul_pos (by cast_linarith) (by cast_linarith))
      (mul_pos (by cast_linarith) (by cast_linarith)))
    (mul_le_mul
      (mul_le_mul (by cast_linarith) (by cast_linarith) (by cast_linarith) (by cast_linarith))
      (mul_le_mul (by cast_linarith) (by cast_linarith) (by cast_linarith) (by cast_linarith))
      (mul_nonneg (by cast_linarith) (by cast_linarith))
      (mul_nonneg (by cast_linarith) (by cast_linarith)))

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
  let u : ℕ → ℝ := fun k => if k0 ≤ k then 1 else 0
  let U : ℝ := ((n : ℝ) + 1) * ((w : ℝ) - k0 + 1) * ((n : ℝ) - w - k0 + 1) / ((n : ℝ) - 2 * t) ^ 2
  let L : ℝ := ((w : ℝ) - t) * ((n : ℝ) - w - t) *
    Real.sqrt (((k0 : ℝ) + 1) * ((n : ℝ) + 1 - t)) / ((n : ℝ) + 1 - 2 * k0) ^ 2
  have hsum (r : ℕ) (f : ℕ → ℝ) :
      ∑ j ∈ range r, f j * (if k0 ≤ j then (1 : ℝ) else 0) = ∑ j ∈ Ico k0 r, f j := by
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    exact sum_congr (Finset.ext fun _ => by simp only [mem_filter, mem_range, mem_Ico]; omega)
      fun _ _ => rfl
  have hray := (hahnFamily hw).rayleigh_bound (hm1.trans hm) ht.le u
  simp only [hahnFamily_poly, hahnFamily_a, hahnFamily_b, hahnFamily_c,
    show ∀ j, (u j) ^ 2 = if k0 ≤ j then 1 else 0 from fun _ => by grind,
    show ∀ j, u j * u (j + 1) = if k0 ≤ j then 1 else 0 from fun _ => by grind, hsum] at hray
  rw [show ∑ k ∈ range t, (if k0 ≤ k then (1 : ℝ) else 0) = (m : ℝ) by
    simpa [show t - k0 = m by omega] using hsum t fun _ => 1] at hray
  have hle : hahnSmallestRoot n w t ≤ ((m : ℝ) * U - 2 * (((m : ℝ) - 1) * L)) / (m : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hm1)).mpr <| hray.trans <| sub_le_sub
      ((sum_le_sum fun j hj => hahnB_le_window_up ht hw (mem_Ico.mp hj).1
        (mem_Ico.mp hj).2).trans_eq (by simp [U, show t - k0 = m by omega]))
      (mul_le_mul_of_nonneg_left
        ((by simp [L, show t - 1 - k0 = m - 1 by omega, Nat.cast_sub hm1] :
          ((m : ℝ) - 1) * L = ∑ _j ∈ Ico k0 (t - 1), L).trans_le
          (sum_le_sum fun j hj => hahnAC_ge_window_lo ht hw (mem_Ico.mp hj).1 (mem_Ico.mp hj).2))
        zero_le_two)
  refine hle.trans_eq ?_
  have _ : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  simp only [U, L, k0, Nat.cast_sub hm]
  field_simp

end RayleighBound

/-! ### Finite-length second MRRW code size upper bounds -/

section FiniteMRRW2

private lemma neg_hahnA_mul_hahnMult_le {n w t : ℕ} (ht : t < w) (hw : 2 * w ≤ n) :
    (-hahnA n w t) * hahnMult n t ≤ (n : ℝ) * (n.choose t : ℝ) := by
  have hd2 : (0 : ℝ) < (n : ℝ) - (t : ℝ) * 2 := by cast_linarith
  rw [show (-hahnA n w t) * hahnMult n t =
      (n.choose t : ℝ) * (((w : ℝ) - t) * ((n : ℝ) - w - t) / ((n : ℝ) - (t : ℝ) * 2)) by
    rw [hahnA, neg_div, neg_neg, hahnMult_eq_choose (by omega : t ≤ n)]
    have _ : (n : ℝ) + 1 - (t : ℝ) * 2 ≠ 0 := by cast_linarith
    have _ : (n : ℝ) + 1 - t ≠ 0 := by cast_linarith
    field_simp, mul_comm (n : ℝ)]
  gcongr
  rw [div_le_iff₀ hd2]
  cast_nlinarith

private theorem exists_hahn_balance_point {n w t : ℕ} (ht1 : 1 ≤ t) (ht : t < w) (hw : 2 * w ≤ n)
    (hcond : (t + 1) * (n - t) ≤ w * (n - w)) :
    ∃ a : ℝ, 1 < a ∧ a < hahnSmallestRoot n w t ∧
      (hahnQNorm n w t).eval a + (hahnQNorm n w (t + 1)).eval a = 0 ∧
      ∀ k ≤ t, 0 < (hahnQNorm n w k).eval a := by
  have hr21 := hahnSmallestRoot_succ_lt ht1 ht hw
  let G : Polynomial ℝ := hahnQNorm n w t + hahnQNorm n w (t + 1)
  have hf_pos : 0 < G.eval (hahnSmallestRoot n w (t + 1)) := by
    simpa [G, hahnSmallestRoot_eval_eq_zero (Nat.succ_pos t) ht hw] using
      hahnQNorm_pos_of_lt_smallestRoot ht1 ht.le hw hr21
  have hf_neg : G.eval (hahnSmallestRoot n w t) < 0 := by
    simpa [G, hahnSmallestRoot_eval_eq_zero ht1 ht.le hw] using
      hahnQNorm_succ_eval_smallestRoot_neg ht1 ht hw
  obtain ⟨a, haI, ha0⟩ := intermediate_value_Icc' hr21.le (Polynomial.continuous G).continuousOn
    ⟨hf_neg.le, hf_pos.le⟩
  have har1 : a < hahnSmallestRoot n w t := haI.2.lt_of_ne fun h => by linarith [h ▸ ha0]
  refine ⟨a, (one_le_hahnSmallestRoot_of (Nat.succ_pos t) ht hw
    (by rwa [show n + 1 - (t + 1) = n - t by omega])).trans_lt
    (haI.1.lt_of_ne fun h => by linarith [h ▸ ha0]), har1, by simpa [G] using ha0, fun k hk => ?_⟩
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
  let G : Polynomial ℝ := hahnQNorm n w t + hahnQNorm n w (t + 1)
  let Q : Polynomial ℝ :=
    ∑ k ∈ range (t + 1), Polynomial.C (hahnMult n k * (hahnQNorm n w k).eval a) * hahnQNorm n w k
  have hmt_pos : 0 < hahnMult n t := by grind
  have hc0_eq : ∑ k ∈ range (w + 1), g k * r k / hahnMult n k = (hahnQNorm n w t).eval a := by
    rw [sum_eq_single t (fun k _ hkt => by grind) (by simp [show t < w + 1 by omega])]
    simp [g, r, mul_div_cancel_left₀ _ hmt_pos.ne']
  have hCD_prod (x : ℝ) :
      ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) * G.eval x =
        (a - x) * Q.eval x := by
    rw [eval_add, eval_sum_hahnQNorm, show ∑ k ∈ range (t + 1), _ = ∑ k ∈ range (t + 1),
      hahnMult n k * (hahnQNorm n w k).eval x * (hahnQNorm n w k).eval a from
      sum_congr rfl fun _ _ => by ring]
    linear_combination hahn_christoffel_darboux ht hw x a +
      (-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval x * ha_sum0
  have hlp := cw_bitstring_delsarte_lp_bound_prod hw C hCw (G := G) (Q := Q) (fun _ _ => by grind)
    (fun k _ => if hkt : k ≤ t then by simpa [r, hkt] using mul_nonneg (by grind) (hqa_pos k hkt).le
      else by simp [r, hkt]) (hc0_eq ▸ hqa_pos t le_rfl)
    (by simp [G, g, add_mul, sum_add_distrib, show t < w + 1 by omega, show t + 1 < w + 1 by omega])
    ((sum_subset (range_mono (by omega : t + 1 ≤ w + 1)) fun k _ hk => by
        simp [r, mt (fun h => mem_range.mpr (Nat.lt_succ_of_le h)) hk]).symm.trans
      (sum_congr rfl fun k hk => by simp [r, Nat.lt_succ_iff.mp (mem_range.mp hk)])).symm
    fun u hu v hv huv => by
      have := hammingDist_eq_two_mul_sub_card_inter_supportEquiv (hCw u hu) (hCw v hv)
      have hx2 : 2 * ((hammingDist u v / 2 : ℕ) : ℝ) = (hammingDist u v : ℝ) := by
        exact_mod_cast (by omega : 2 * (hammingDist u v / 2) = hammingDist u v)
      set x : ℝ := ((hammingDist u v / 2 : ℕ) : ℝ)
      refine nonpos_of_mul_nonpos_right ?_
        (mul_pos (mul_pos (by grind : 0 < -hahnA n w t) hmt_pos) (hqa_pos t le_rfl))
      rw [eval_mul, show ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) *
          (G.eval x * Q.eval x) = (a - x) * (Q.eval x) ^ 2 by
        linear_combination Q.eval x * hCD_prod x]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hCd u hu v hv huv, har1]) (sq_nonneg _)
  have _ : 0 < -hahnA n w t := by grind
  rw [show G.eval 0 = 2 by simp [G, one_add_one_eq_two], hc0_eq,
    show 2 * Q.eval 0 / (hahnQNorm n w t).eval a = 4 * (-hahnA n w t) * hahnMult n t / a by
      have h0 : ((-hahnA n w t) * hahnMult n t * (hahnQNorm n w t).eval a) * 2 = a * Q.eval 0 := by
        simpa [G, one_add_one_eq_two] using hCD_prod 0
      field_simp [(hqa_pos t le_rfl).ne', (zero_lt_one.trans ha1).ne']
      linear_combination -2 * h0] at hlp
  exact (hlp.trans (div_le_self (by positivity) ha1.le)).trans
    (by linarith [neg_hahnA_mul_hahnMult_le ht hw])

private theorem exists_translated_shell {n : ℕ} (w : ℕ) (D : ℕ → Prop)
    (C : Finset (Fin n → Bool)) (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → D (hammingDist x y)) :
    ∃ S : Finset (Fin n → Bool), C.card * n.choose w ≤ 2 ^ n * S.card ∧
      (∀ x ∈ S, BitString.weight x = w) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D (hammingDist x y) := by
  obtain ⟨v, hv⟩ := exists_card_mul_choose_le_pow_mul_filter_hammingDist_eq C w
  refine ⟨(C.filter fun c => hammingDist c v = w).image (· + v),
    (card_image_of_injective _ (add_left_injective v)).symm ▸ by simpa using hv,
    forall_mem_image.mpr fun c hc => BitString.hammingDist_eq_weight_add c v ▸ (mem_filter.mp hc).2,
    forall_mem_image.mpr fun x hx => forall_mem_image.mpr fun y hy hxy => by
      rw [show hammingDist (x + v) (y + v) = hammingDist x y from
        hammingDist_comp (fun i b => b + v i) fun i => add_left_injective (v i)]
      exact hC x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (mt (congrArg (· + v)) hxy)⟩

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
  have hb := cw_bitstring_delsarte_lp_bound hm hw S hSw (c := fun k => (c k : ℝ))
    (Nat.cast_pos.mpr hc) (fun _ _ => Nat.cast_nonneg _) rfl fun x hx y hy hxy => by
      have := hSd x hx y hy hxy
      have := hammingDist_pos.mpr hxy
      have := hammingDist_eq_two_mul_sub_card_inter_supportEquiv (hSw x hx) (hSw y hy)
      simpa only [eval_sum_hahnQNorm, hahnQNorm_eval_natCast, hahnDualValue, Rat.cast_zero,
        Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
        Rat.cast_natCast] using
        (Rat.cast_le (K := ℝ)).2 (hsign (hammingDist x y / 2) (by omega) (by omega) (by omega))
  simp only [eval_sum_hahnQNorm, hahnQNorm_eval_zero, mul_one] at hb
  exact (Nat.le_div_iff_mul_le hc).2 (by exact_mod_cast (le_div_iff₀ (Nat.cast_pos.mpr hc)).mp hb)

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
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 5 ≤ hammingDist x y) : C.card ≤ 12 :=
  (card_le_of_hahnDualValue_nonpos (by decide : 1 ≤ 4) (by decide : 2 * 4 ≤ 9)
    (fun k => if k = 0 then 7 else 20) (by decide) (fun i _ hi hd => by
      rcases show i = 3 ∨ i = 4 by omega with rfl | rfl <;>
      · simp only [hahnDualValue, sum_range_succ, sum_range_zero, zero_add,
          Nat.choose_zero_right, Nat.choose_one_right]
        norm_num) C hC).trans (by decide)

-- Higher-degree witness (n = 12, w = 6, m = 3, d = 6): certifies the exact constant-weight bound
-- A(12, 6, 6) ≤ 22 using degree-3 Hahn coefficients [1, 9, 10, 2] where degree 1 cannot certify
-- (q_1(3; 12, 6) = 0).
private example (S : Finset (Fin 12 → Bool)) (hSw : ∀ x ∈ S, BitString.weight x = 6)
    (hSd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 6 ≤ hammingDist x y) : S.card ≤ 22 := by
  have hch : Nat.choose 11 2 = 55 ∧ Nat.choose 10 2 = 45 ∧ Nat.choose 10 3 = 120 ∧
      Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 4 2 = 6 ∧
      Nat.choose 5 2 = 10 ∧ Nat.choose 5 3 = 10 := by decide
  exact (cw_card_le_of_hahnDualValue_nonpos (by decide : 3 ≤ 6) (by decide : 2 * 6 ≤ 12)
    (fun | 0 => 1 | 1 => 9 | 2 => 10 | 3 => 2 | _ => 0) (by decide) (fun i _ hi hd => by
      rcases show i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega with rfl | rfl | rfl | rfl <;>
      · simp only [hahnDualValue, sum_range_succ, sum_range_zero, zero_add,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self]
        norm_num [hch]) S hSw hSd).trans (by decide)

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
  exact (by exact_mod_cast hv : (C.card : ℝ) * _ ≤ _).trans
    (mul_le_mul_of_nonneg_left (mrrw2_cw_card_le ht1 ht hw hcond S hSw hSd) (by positivity))

end FiniteMRRW2

end Cslib.Code
