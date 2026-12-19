/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.SponsoredSearch.FirstPrice.Mechanism
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Bernstein interim click-through-rate polynomial

Analytic properties of `interimCtrPoly μ n p` giving the interim expected CTR of a bidder with CDF
`p` against `n - 1` i.i.d. rivals playing a common strictly increasing strategy
([LahaiePennockSaberiVohra2007], §28.3.2, p. 705). Direct term-by-term differentiation via
`Nat.add_one_mul_choose_eq` and `Nat.choose_mul_succ_eq` yields monotonicity and strict
monotonicity on `[0, 1]`.

## Main definitions

* `Cslib.GameTheory.SponsoredSearch.interimCtrPoly`: Bernstein interim CTR polynomial.

## Main results

* `Cslib.GameTheory.SponsoredSearch.continuous_interimCtrPoly`, `interimCtrPoly_nonneg`,
  `interimCtrPoly_le_slotCtr_zero`, `interimCtrPoly_pos`: continuity and bounds on `[0, 1]`.
* `Cslib.GameTheory.SponsoredSearch.monotoneOn_interimCtrPoly`, `strictMonoOn_interimCtrPoly`:
  monotonicity and strict monotonicity on `[0, 1]`.

## References

* [S. Lahaie, D. M. Pennock, A. Saberi, and R. V. Vohra, *Sponsored Search Auctions*, Ch. 28 in
  *Algorithmic Game Theory*][LahaiePennockSaberiVohra2007]
-/

open Set

public section

namespace Cslib.GameTheory.SponsoredSearch

variable {k : ℕ}

/-- Bernstein polynomial giving the interim expected CTR of a bidder whose value has CDF `p`
against `n - 1` i.i.d. competitors playing a common strictly increasing strategy:
`∑ r : Fin n, slotCtr μ r * C(n - 1, r) * (1 - p)^r * p^(n - 1 - r)`. -/
@[expose] def interimCtrPoly (μ : Fin k → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ r : Fin n, slotCtr μ r.val * ((n - 1).choose r.val : ℝ) * (1 - p) ^ r.val * p ^ (n - 1 - r.val)

private def bernsteinBasis (m r : ℕ) (p : ℝ) : ℝ :=
  (m.choose r : ℝ) * (1 - p) ^ r * p ^ (m - r)

private theorem bernsteinBasis_nonneg (m r : ℕ) {p : ℝ} (hp : p ∈ Icc 0 1) :
    0 ≤ bernsteinBasis m r p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.2 hp.2) _))
    (pow_nonneg hp.1 _)

private theorem bernsteinBasis_pos {m r : ℕ} (hrm : r ≤ m) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 < bernsteinBasis m r p :=
  mul_pos (mul_pos (Nat.cast_pos.2 (Nat.choose_pos hrm)) (pow_pos (sub_pos.2 hp.2) _))
    (pow_pos hp.1 _)

private theorem interimCtrPoly_eq_sum_bernstein (μ : Fin k → ℝ) (n : ℕ) (p : ℝ) :
    interimCtrPoly μ n p = ∑ r : Fin n, slotCtr μ r.val * bernsteinBasis (n - 1) r.val p :=
  Finset.sum_congr rfl fun _ _ => by simp only [bernsteinBasis, mul_assoc]

private theorem sum_bernsteinBasis (m : ℕ) (p : ℝ) :
    ∑ r ∈ Finset.range (m + 1), bernsteinBasis m r p = 1 := by
  have h := add_pow (1 - p) p m
  rw [sub_add_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun r _ => by
    dsimp only [bernsteinBasis]
    ring

private theorem hasDerivAt_bernsteinBasis (m r : ℕ) (p : ℝ) :
    HasDerivAt (bernsteinBasis (m + 1) r)
      (((m + 1 : ℕ) : ℝ) *
        (bernsteinBasis m r p - if r = 0 then 0 else bernsteinBasis m (r - 1) p)) p := by
  have hd1 : HasDerivAt (fun q : ℝ => (1 - q) ^ r) (-(r : ℝ) * (1 - p) ^ (r - 1)) p :=
    (((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)).pow r).congr_deriv (by ring)
  rw [show bernsteinBasis (m + 1) r =
      fun q => ((m + 1).choose r : ℝ) * ((1 - q) ^ r * q ^ (m + 1 - r))
    from funext fun _ => by simp only [bernsteinBasis, mul_assoc]]
  refine ((hd1.fun_mul (hasDerivAt_pow (m + 1 - r) p)).const_mul
    ((m + 1).choose r : ℝ)).congr_deriv ?_
  have hc2 : ((m + 1).choose r : ℝ) * ((m + 1 - r : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) * (m.choose r : ℝ) := by
    exact_mod_cast (Nat.choose_mul_succ_eq m r).symm.trans (Nat.mul_comm _ _)
  rcases r with _ | j
  · simp only [bernsteinBasis, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, neg_zero,
      zero_mul, Nat.sub_zero, pow_zero, one_mul, mul_one, Nat.add_sub_cancel, ↓reduceIte, sub_zero]
    ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, bernsteinBasis]
    have hc1 : ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm
    rw [Nat.succ_sub_succ] at hc2 ⊢
    rw [show m - j - 1 = m - (j + 1) by omega]
    linear_combination
      -(1 - p) ^ j * p ^ (m - j) * hc1 + (1 - p) ^ (j + 1) * p ^ (m - (j + 1)) * hc2

private theorem hasDerivAt_interimCtrPoly {n : ℕ} (hn : 2 ≤ n) (μ : Fin k → ℝ) (p : ℝ) :
    HasDerivAt (interimCtrPoly μ n)
      (∑ m ∈ Finset.range (n - 1),
        (slotCtr μ m - slotCtr μ (m + 1)) *
          (((n - 1 : ℕ) : ℝ) * bernsteinBasis (n - 2) m p)) p := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  rw [show interimCtrPoly μ (d + 2) = fun q =>
      ∑ r ∈ Finset.range (d + 2), slotCtr μ r * bernsteinBasis (d + 1) r q from funext fun q => by
    rw [interimCtrPoly_eq_sum_bernstein, show d + 2 - 1 = d + 1 from rfl,
      Fin.sum_univ_eq_sum_range (f := fun r => slotCtr μ r * bernsteinBasis (d + 1) r q)]]
  refine (HasDerivAt.fun_sum fun r _ =>
    (hasDerivAt_bernsteinBasis d r p).const_mul (slotCtr μ r)).congr_deriv ?_
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.add_sub_cancel, show d + 2 - 1 = d + 1 from rfl]
  rw [Finset.sum_range_succ (fun r => slotCtr μ r * (((d + 1 : ℕ) : ℝ) * bernsteinBasis d r p)),
    Finset.sum_range_succ' (fun r => slotCtr μ r *
      (((d + 1 : ℕ) : ℝ) * if r = 0 then 0 else bernsteinBasis d (r - 1) p))]
  simp only [bernsteinBasis, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self d), Nat.cast_zero,
    zero_mul, mul_zero, add_zero, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel,
    ← Finset.sum_sub_distrib, sub_mul]

theorem continuous_interimCtrPoly (μ : Fin k → ℝ) (n : ℕ) : Continuous (interimCtrPoly μ n) := by
  unfold interimCtrPoly
  fun_prop

theorem interimCtrPoly_nonneg {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (n : ℕ) {p : ℝ}
    (hp : p ∈ Icc 0 1) : 0 ≤ interimCtrPoly μ n p := by
  rw [interimCtrPoly_eq_sum_bernstein]
  exact Finset.sum_nonneg fun r _ =>
    mul_nonneg (slotCtr_nonneg hμ_nn r.val) (bernsteinBasis_nonneg (n - 1) r.val hp)

theorem interimCtrPoly_le_slotCtr_zero {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Icc 0 1) :
    interimCtrPoly μ n p ≤ slotCtr μ 0 := by
  rw [interimCtrPoly_eq_sum_bernstein]
  calc ∑ r : Fin n, slotCtr μ r.val * bernsteinBasis (n - 1) r.val p
      ≤ ∑ r : Fin n, slotCtr μ 0 * bernsteinBasis (n - 1) r.val p :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
          (slotCtr_antitone hμ hμ_nn (Nat.zero_le _)) (bernsteinBasis_nonneg (n - 1) r.val hp)
    _ = slotCtr μ 0 * ∑ r ∈ Finset.range (n - 1 + 1), bernsteinBasis (n - 1) r p := by
        rw [Finset.mul_sum, Nat.sub_add_cancel hn,
          Fin.sum_univ_eq_sum_range (f := fun r => slotCtr μ 0 * bernsteinBasis (n - 1) r p)]
    _ = slotCtr μ 0 := by rw [sum_bernsteinBasis, mul_one]

theorem interimCtrPoly_pos {μ : Fin k → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) (hμ0 : 0 < slotCtr μ 0)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ∈ Ioc 0 1) :
    0 < interimCtrPoly μ n p := by
  rw [interimCtrPoly_eq_sum_bernstein]
  have h0 : 0 < slotCtr μ 0 * bernsteinBasis (n - 1) 0 p := by
    simp only [bernsteinBasis, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul,
      Nat.sub_zero]
    exact mul_pos hμ0 (pow_pos hp.1 _)
  exact h0.trans_le <| Finset.single_le_sum
    (f := fun r : Fin n => slotCtr μ r.val * bernsteinBasis (n - 1) r.val p)
    (fun r _ => mul_nonneg (slotCtr_nonneg hμ_nn r.val)
      (bernsteinBasis_nonneg (n - 1) r.val ⟨hp.1.le, hp.2⟩))
    (Finset.mem_univ (⟨0, hn⟩ : Fin n))

private theorem deriv_term_nonneg {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (n m : ℕ) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 ≤ (slotCtr μ m - slotCtr μ (m + 1)) * (((n - 1 : ℕ) : ℝ) * bernsteinBasis (n - 2) m p) :=
  mul_nonneg (sub_nonneg.2 (slotCtr_antitone hμ hμ_nn (Nat.le_succ m)))
    (mul_nonneg (Nat.cast_nonneg _) (bernsteinBasis_nonneg (n - 2) m ⟨hp.1.le, hp.2.le⟩))

/-- For weakly decreasing nonnegative CTRs, `interimCtrPoly μ n` is monotone on `[0, 1]`. -/
theorem monotoneOn_interimCtrPoly {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    (n : ℕ) : MonotoneOn (interimCtrPoly μ n) (Icc 0 1) := by
  rcases lt_or_ge n 2 with hn | hn
  · interval_cases n <;> exact fun _ _ _ _ _ => by simp [interimCtrPoly]
  · refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (continuous_interimCtrPoly μ n).continuousOn
      (fun p _ => (hasDerivAt_interimCtrPoly hn μ p).differentiableAt.differentiableWithinAt)
      fun p hp => ?_
    rw [(hasDerivAt_interimCtrPoly hn μ p).deriv]
    exact Finset.sum_nonneg fun m _ =>
      deriv_term_nonneg hμ hμ_nn n m (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ hp)

/-- When `n ≥ 2` and the CTRs drop strictly at some rank `< n - 1` (e.g., `k < n` with `μ 0 > 0`,
or `k ≥ 2` with `StrictAnti μ`), `interimCtrPoly μ n` is **strictly increasing** on `[0, 1]`. -/
theorem strictMonoOn_interimCtrPoly {μ : Fin k → ℝ} (hμ : Antitone μ) (hμ_nn : ∀ i, 0 ≤ μ i)
    {n : ℕ} (hn : 2 ≤ n) (hdrop : ∃ m : ℕ, m + 1 < n ∧ slotCtr μ (m + 1) < slotCtr μ m) :
    StrictMonoOn (interimCtrPoly μ n) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (continuous_interimCtrPoly μ n).continuousOn fun p hp => ?_
  rw [interior_Icc] at hp
  rw [(hasDerivAt_interimCtrPoly hn μ p).deriv]
  obtain ⟨m₀, hm₀, hlt⟩ := hdrop
  exact (mul_pos (sub_pos.2 hlt)
    (mul_pos (Nat.cast_pos.2 (by omega)) (bernsteinBasis_pos (by omega) hp))).trans_le <|
    Finset.single_le_sum (fun m _ => deriv_term_nonneg hμ hμ_nn n m hp)
      (Finset.mem_range.2 (by omega))

end Cslib.GameTheory.SponsoredSearch
