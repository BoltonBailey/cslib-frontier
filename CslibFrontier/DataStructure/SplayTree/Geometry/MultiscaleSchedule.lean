/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniform doubly exponential multiscale contraction schedule

This module provides a uniform doubly exponential contraction schedule for multiscale grid
recurrences. The contraction coefficient, threshold base, and initial width exponent are fixed
before the input length is chosen, making the weighted polylogarithmic and boundary error sums
geometrically summable.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.logFactor`: polylogarithmic factor
  `(1 + Nat.log 2 (2 * d)) ^ a` arising from a step of factor `d`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.Multiscale.exists_linear_constant_of_grid_step`: a
  uniform linear bound from any admissible multiscale grid-step recurrence.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry.Multiscale

/-! ### Public schedule parameter and private internals -/

/-- Polylogarithmic factor `(1 + Nat.log 2 (2 * d)) ^ a` arising from a step of factor `d`. -/
@[expose] def logFactor (a d : ℕ) : ℕ := (1 + Nat.log 2 (2 * d)) ^ a

private def width (L i : ℕ) : ℕ := 2 ^ (L * 2 ^ i)

private def activeBands (m D : ℕ) : ℕ := if D < m then m ⌈/⌉ D else 0

/-! ### Private accounting and doubly exponential schedule internals -/

private theorem weighted_contraction_sum_bound (E W loss error : ℕ → ℝ) (L : ℕ)
    (hW : ∀ i, 0 ≤ W i)
    (hstep : ∀ i < L, E i ≤ loss i * E (i + 1) + error i)
    (hweight : ∀ i < L, W (i + 1) = W i * loss i) :
    W 0 * E 0 ≤ W L * E L + ∑ i ∈ Finset.range L, W i * error i := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprefix := ih (fun i hi => hstep i (by omega)) (fun i hi => hweight i (by omega))
    have hlast := mul_le_mul_of_nonneg_left (hstep L (by omega)) (hW L)
    rw [mul_add, ← mul_assoc, ← hweight L (by omega)] at hlast
    rw [Finset.sum_range_succ]
    linarith

private def weightExponent (c b w : ℕ) : ℕ → ℕ
  | 0 => w
  | i + 1 => 2 * weightExponent c b w i + i + c + b

private def weight (c b w i : ℕ) : ℕ := 2 ^ weightExponent c b w i

private def threshold (c b w i : ℕ) : ℕ := 2 ^ (b + i + weightExponent c b w i)

private def growthExponent (c b w : ℕ) : ℕ := w + c + b + 1

@[irreducible] private def widthAux (K a : ℕ) : ℕ := 8 * (a + K + 3)

@[irreducible] private def widthExponent (K a : ℕ) : ℕ := 2 ^ widthAux K a

private theorem weightExponent_identity (c b w i : ℕ) :
    weightExponent c b w i + c + b + i + 1 = growthExponent c b w * 2 ^ i := by
  induction i with
  | zero => simp [weightExponent, growthExponent]
  | succ i ih =>
    simp only [weightExponent, pow_succ]
    linarith

private theorem weight_succ (c b w i : ℕ) :
    weight c b w (i + 1) = 2 ^ c * threshold c b w i * weight c b w i := by
  simp only [weight, threshold, weightExponent, ← pow_add]
  congr 1
  omega

private theorem width_succ (L i : ℕ) : width L (i + 1) = width L i * width L i := by
  simp only [width, pow_succ, ← pow_add]
  congr 1
  ring

private theorem widthExponent_large (K a : ℕ) :
    3 * K + a * (widthAux K a + 3) + 2 ≤ widthExponent K a := by
  have hsq : 2 * (4 * (a + K + 3)) ^ 2 + 1 ≤ 2 ^ (8 * (a + K + 3)) := by
    simpa only [show 2 * (4 * (a + K + 3)) = 8 * (a + K + 3) by omega] using
      Nat.two_mul_sq_add_one_le_two_pow_two_mul (4 * (a + K + 3))
  unfold widthExponent widthAux
  exact (show 3 * K + a * (8 * (a + K + 3) + 3) + 2 ≤ 2 * (4 * (a + K + 3)) ^ 2 + 1 by
    nlinarith).trans hsq

private theorem logFactor_le (K a i : ℕ) :
    logFactor a (width (widthExponent K a) i) ≤ 2 ^ (a * (widthAux K a + i + 2)) := by
  let M := widthAux K a
  let L := widthExponent K a
  have hlog : 1 + Nat.log 2 (2 * width L i) = L * 2 ^ i + 2 := by
    rw [show 2 * width L i = 2 ^ (L * 2 ^ i + 1) by simp only [width, pow_succ, Nat.mul_comm],
      Nat.log_pow (by decide : 1 < 2)]
    omega
  have hbase : L * 2 ^ i + 2 ≤ 2 ^ (M + i + 2) := by
    have hL : L = 2 ^ M := by
      unfold L widthExponent
      rfl
    rw [hL, pow_add, pow_add]
    have : 0 < 2 ^ M * 2 ^ i := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    omega
  rw [logFactor, hlog, Nat.mul_comm a, pow_mul]
  exact Nat.pow_le_pow_left hbase a

private theorem matrixNumerator_geometric_bound (c b w a i : ℕ) :
    2 ^ (i + 1) * (weight c b w i * threshold c b w i ^ 2 *
      logFactor a (width (widthExponent (growthExponent c b w) a) i)) ≤
        width (widthExponent (growthExponent c b w) a) i := by
  let K := growthExponent c b w
  let M := widthAux K a
  let L := widthExponent K a
  have hwid : weightExponent c b w i + c + b + i + 1 = K * 2 ^ i := weightExponent_identity c b w i
  have hW : weight c b w i ≤ 2 ^ (K * 2 ^ i) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk : threshold c b w i ≤ 2 ^ (K * 2 ^ i) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlog := logFactor_le K a i
  have hi : i + 1 ≤ 2 ^ i := Nat.lt_two_pow_self
  have hL : 3 * K + a * (M + 3) + 2 ≤ L := widthExponent_large K a
  have hexp : i + 1 + (K * 2 ^ i + 2 * (K * 2 ^ i) + a * (M + i + 2)) ≤ L * 2 ^ i := by
    have : a * (M + i + 2) ≤ a * ((M + 3) * 2 ^ i) :=
      Nat.mul_le_mul_left a (by nlinarith [Nat.one_le_two_pow (n := i)])
    nlinarith
  refine (show _ ≤ 2 ^ (i + 1) * (2 ^ (K * 2 ^ i) * (2 ^ (K * 2 ^ i)) ^ 2 *
      2 ^ (a * (M + i + 2))) by gcongr).trans ?_
  rw [← pow_mul, Nat.mul_comm (K * 2 ^ i) 2, ← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) hexp

private theorem activeBands_mul_width_le (m D : ℕ) : activeBands m D * D ≤ 2 * m := by
  unfold activeBands
  split_ifs with hactive
  · rcases Nat.eq_zero_or_pos D with rfl | h0
    · simp
    · exact (Nat.ceilDiv_mul_lt h0).le.trans (by omega)
  · simp

private theorem sum_mul_inverse_two_pow_succ_le (C : ℝ) (hC : 0 ≤ C) (J : ℕ) :
    ∑ i ∈ Finset.range J, C * ((1 : ℝ) / 2 ^ (i + 1)) ≤ C := by
  have h : ∑ i ∈ Finset.range J, C * ((1 : ℝ) / 2 ^ (i + 1)) = C - C / 2 ^ J := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  exact h.trans_le (sub_le_self C (by positivity))

private noncomputable def stepError (m c b w a L : ℕ) (N : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ c *
    (N / threshold c b w i +
      (activeBands m (width L i) : ℝ) * (threshold c b w i : ℝ) ^ 2 *
        logFactor a (width L i) +
      (activeBands m (width L i) : ℝ) * width L i / threshold c b w i)

private theorem weight_mul_stepError_le (m c b w a i : ℕ) (N : ℝ) :
    (weight c b w i : ℝ) * stepError m c b w a (widthExponent (growthExponent c b w) a) N i ≤
      (2 : ℝ) ^ c * (2 * N / (2 : ℝ) ^ b + 2 * (m : ℝ) + 4 * (m : ℝ) / (2 : ℝ) ^ b) *
        ((1 : ℝ) / 2 ^ (i + 1)) := by
  let L := widthExponent (growthExponent c b w) a
  have hratio : (weight c b w i : ℝ) / threshold c b w i =
      2 / (2 : ℝ) ^ b * (1 / 2 ^ (i + 1)) := by
    unfold weight threshold
    push_cast
    rw [pow_add, pow_add, pow_succ]
    field_simp
  have hband : (activeBands m (width L i) : ℝ) * width L i ≤ 2 * (m : ℝ) := by
    exact_mod_cast activeBands_mul_width_le m (width L i)
  have hnum : (2 : ℝ) ^ (i + 1) * ((weight c b w i : ℝ) * (threshold c b w i : ℝ) ^ 2 *
      logFactor a (width L i)) ≤ width L i := by
    exact_mod_cast matrixNumerator_geometric_bound c b w a i
  have hmat : (weight c b w i : ℝ) * ((activeBands m (width L i) : ℝ) *
      (threshold c b w i : ℝ) ^ 2 * logFactor a (width L i)) ≤
      2 * (m : ℝ) * (1 / 2 ^ (i + 1)) := by
    have hmul := mul_le_mul hband hnum (by positivity) (by positivity)
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_right (by linarith)
      (Nat.cast_pos.mpr (Nat.pow_pos (by decide)) : (0 : ℝ) < width L i)
  have hbdry : (weight c b w i : ℝ) * ((activeBands m (width L i) : ℝ) * width L i /
      threshold c b w i) ≤ 4 * (m : ℝ) / (2 : ℝ) ^ b * (1 / 2 ^ (i + 1)) := by
    rw [← mul_div_assoc, mul_div_right_comm]
    refine (show _ ≤ (weight c b w i : ℝ) / threshold c b w i * (2 * (m : ℝ)) by gcongr).trans_eq ?_
    rw [hratio]
    ring
  have h1 : (weight c b w i : ℝ) * (N / threshold c b w i) =
      2 * N / (2 : ℝ) ^ b * (1 / 2 ^ (i + 1)) := by
    rw [← mul_div_assoc, mul_div_right_comm, hratio]
    ring
  have hsum := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add h1.le hmat) hbdry) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c)
  have hlhs : (weight c b w i : ℝ) * stepError m c b w a L N i =
      (2 : ℝ) ^ c * ((weight c b w i : ℝ) * (N / threshold c b w i) +
        (weight c b w i : ℝ) * ((activeBands m (width L i) : ℝ) *
          (threshold c b w i : ℝ) ^ 2 * logFactor a (width L i)) +
        (weight c b w i : ℝ) * ((activeBands m (width L i) : ℝ) * width L i /
          threshold c b w i)) := by
    dsimp only [stepError]
    ring
  rw [hlhs]
  exact hsum.trans_eq (by ring)

private theorem scheduled_contraction_bound (m c b w a J : ℕ) (N : ℝ) (E : ℕ → ℝ)
    (hN : 0 ≤ N)
    (hstep : ∀ i < J, E i ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) * E (i + 1) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i)
    (hterminal : E J = 0) :
    (2 : ℝ) ^ w * E 0 ≤ (2 : ℝ) ^ c *
      (2 * N / (2 : ℝ) ^ b + 2 * (m : ℝ) + 4 * (m : ℝ) / (2 : ℝ) ^ b) := by
  let L := widthExponent (growthExponent c b w) a
  have hunroll := weighted_contraction_sum_bound E (fun i => weight c b w i)
    (fun i => (2 : ℝ) ^ c * threshold c b w i) (stepError m c b w a L N) J
    (fun i => by positivity) hstep fun i _ => by
      rw [weight_succ]
      push_cast
      ring
  have hW0 : (weight c b w 0 : ℝ) = (2 : ℝ) ^ w := by
    simp only [weight, weightExponent, Nat.cast_pow, Nat.cast_ofNat]
  rw [hterminal, mul_zero, zero_add, hW0] at hunroll
  exact hunroll.trans ((Finset.sum_le_sum fun i _ => weight_mul_stepError_le m c b w a i N).trans
    (sum_mul_inverse_two_pow_succ_le _ (by positivity) J))

private theorem logFactor_mono (a : ℕ) {d e : ℕ} (hde : d ≤ e) :
    logFactor a d ≤ logFactor a e :=
  Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.log_mono_right (by omega)) 1) a

private theorem width_two_le (K a i : ℕ) : 2 ≤ width (widthExponent K a) i := by
  unfold width widthExponent
  exact (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))

private theorem profile_contraction_step (m c b w a : ℕ) (N : ℝ) (F : ℕ → ℝ)
    (hb : 1 ≤ b) (hN : 0 ≤ N) (hterminal : ∀ D, m ≤ D → F D = 0)
    (hgrid : ∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
      F D ≤ (2 : ℝ) ^ c *
        ((k : ℝ) * F (D * d) + N / k +
          ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
          ((m ⌈/⌉ D : ℕ) : ℝ) * d / k)) (i : ℕ) :
    F (width (widthExponent (growthExponent c b w) a) i) ≤
      (2 : ℝ) ^ c * (threshold c b w i : ℝ) *
          F (width (widthExponent (growthExponent c b w) a) (i + 1)) +
        stepError m c b w a (widthExponent (growthExponent c b w) a) N i := by
  let L := widthExponent (growthExponent c b w) a
  let D := width L i
  by_cases hDm : D < m
  · let n := m ⌈/⌉ D
    let k := threshold c b w i
    let d := min D n
    have hD : 0 < D := Nat.pow_pos (by decide)
    have hk2 : 2 ≤ k :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have := Nat.le_ceilDiv_mul (a := m) hD
      nlinarith
    have hFn : F (D * d) ≤ F (width L (i + 1)) := by
      by_cases hDn : D ≤ n
      · rw [show d = D from min_eq_left hDn, width_succ]
      · have hmDn : m ≤ D * n := Nat.mul_comm D n ▸ Nat.le_ceilDiv_mul hD
        rw [show d = n from min_eq_right (le_of_not_ge hDn), hterminal _ hmDn, hterminal _
          ((width_succ L i).symm ▸ hmDn.trans (Nat.mul_le_mul_left D (le_of_not_ge hDn)))]
    have hdD : d ≤ D := min_le_left _ _
    have hlog : (logFactor a d : ℝ) ≤ logFactor a D := by exact_mod_cast logFactor_mono a hdD
    have hstep := (hgrid D d k hD (le_min (width_two_le _ _ _) hn2) (min_le_right _ _) hk2).trans
      (show _ ≤ (2 : ℝ) ^ c * ((k : ℝ) * F (width L (i + 1)) + N / k +
        (n : ℝ) * (k : ℝ) ^ 2 * logFactor a D + (n : ℝ) * D / k) by gcongr)
    dsimp only [stepError, activeBands]
    rw [ite_eq_left hDm]
    dsimp only [k, D] at hstep ⊢
    linarith
  · rw [hterminal D (le_of_not_gt hDm),
      hterminal _ ((le_of_not_gt hDm).trans
        ((width_succ L i).symm ▸ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))]
    simp only [mul_zero, zero_add]
    unfold stepError
    positivity

private def scheduleB (c C₀ : ℕ) : ℕ := 16 * 2 ^ c * C₀

private def scheduleD0 (c a C₀ : ℕ) : ℕ :=
  let b := scheduleB c C₀
  width (widthExponent (growthExponent c b (c + b)) a) 0

private noncomputable def scheduleLinear (c a C₀ : ℕ) : ℝ :=
  let B : ℝ := ((2 ^ scheduleB c C₀ : ℕ) : ℝ)
  let D₀ := scheduleD0 c a C₀
  1 + (2 : ℝ) ^ c * (B ^ 2 * logFactor a D₀ + (D₀ : ℝ) / B + 2 + 4 / B)

private theorem linear_bound_from_step_coef {c C₀ : ℕ} (hC₀ : 0 < C₀)
    {m : ℕ} {N G linear : ℝ} (hN : 0 ≤ N)
    (hcount : N ≤ (C₀ : ℝ) * ((m : ℝ) + G))
    (hpre : G ≤ linear * (m : ℝ) + (3 * (2 : ℝ) ^ c / (2 ^ scheduleB c C₀ : ℕ)) * N) :
    N ≤ (4 * (C₀ : ℝ) * (linear + 1) / 3) * (m : ℝ) := by
  have hBlarge : 16 * (2 : ℝ) ^ c * C₀ ≤ (2 ^ scheduleB c C₀ : ℕ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := scheduleB c C₀)).le
  have hcoef : 3 * (2 : ℝ) ^ c / (2 ^ scheduleB c C₀ : ℕ) ≤ 1 / (4 * (C₀ : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hBlarge, show (0 : ℝ) ≤ (2 : ℝ) ^ c * C₀ by positivity]
  have hmult := mul_le_mul_of_nonneg_left
    (hpre.trans (by gcongr : _ ≤ linear * (m : ℝ) + 1 / (4 * (C₀ : ℝ)) * N))
    (by positivity : 0 ≤ 4 * (C₀ : ℝ))
  rw [mul_add, one_div_mul_eq_div, mul_div_cancel₀ N (by positivity : (4 * (C₀ : ℝ)) ≠ 0)] at hmult
  nlinarith

/-- A fixed grid-step coefficient, logarithm degree, and point-to-group coefficient yield a single
linear constant for every input length. -/
theorem exists_linear_constant_of_grid_step (c a C₀ : ℕ) :
    ∃ A : ℝ, ∀ (m : ℕ) (N G : ℝ) (F : ℕ → ℝ),
      N ≤ (C₀ : ℝ) * ((m : ℝ) + G) → G ≤ (m : ℝ) + F 1 →
      (∀ D, m ≤ D → F D = 0) →
      (∀ D d k : ℕ, 0 < D → 2 ≤ d → d ≤ m ⌈/⌉ D → 2 ≤ k →
        F D ≤ (2 : ℝ) ^ c *
          ((k : ℝ) * F (D * d) + N / k +
            ((m ⌈/⌉ D : ℕ) : ℝ) * (k : ℝ) ^ 2 * logFactor a d +
            ((m ⌈/⌉ D : ℕ) : ℝ) * d / k)) →
      N ≤ A * (m : ℝ) := by
  by_cases hC₀ : C₀ = 0
  · subst hC₀
    exact ⟨0, fun _ _ _ _ hcount _ _ _ => by simpa only [Nat.cast_zero, zero_mul] using hcount⟩
  have hC₀pos : 0 < C₀ := Nat.pos_of_ne_zero hC₀
  refine ⟨4 * (C₀ : ℝ) * (scheduleLinear c a C₀ + 1) / 3,
    fun m N G F hcount hG hterminal hgrid => ?_⟩
  by_cases hN : 0 ≤ N
  · rcases lt_trichotomy m 1 with hm0 | rfl | hm2
    · obtain rfl : m = 0 := by omega
      have hG0 : G ≤ 0 := by simpa only [Nat.cast_zero, hterminal 1 (by decide), add_zero] using hG
      simp only [Nat.cast_zero, zero_add, mul_zero] at hcount ⊢
      nlinarith [show (0 : ℝ) ≤ C₀ by positivity]
    · have hG1 : G ≤ 1 := by simpa only [Nat.cast_one, hterminal 1 le_rfl, add_zero] using hG
      have hlin : 0 ≤ scheduleLinear c a C₀ - 1 := by
        unfold scheduleLinear
        simp only [add_sub_cancel_left]
        positivity
      simp only [Nat.cast_one, mul_one] at hcount ⊢
      nlinarith [show (0 : ℝ) ≤ C₀ by positivity]
    · let b := scheduleB c C₀
      let B := 2 ^ b
      let D₀ := scheduleD0 c a C₀
      have hbpos : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) hC₀pos
      have hB₂ : 2 ≤ B :=
        (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hFd : F (min m D₀) = F D₀ := by
        by_cases hmD₀ : m ≤ D₀
        · rw [min_eq_left hmD₀, hterminal m le_rfl, hterminal D₀ hmD₀]
        · rw [min_eq_right (le_of_not_ge hmD₀)]
      have hfirst := hgrid 1 (min m D₀) B (by decide) (le_min hm2 (width_two_le _ _ 0))
        (by simpa only [ceilDiv_one] using min_le_left m D₀) hB₂
      rw [one_mul, ceilDiv_one, hFd] at hfirst
      have hlog : (logFactor a (min m D₀) : ℝ) ≤ logFactor a D₀ := by
        exact_mod_cast logFactor_mono a (min_le_right m D₀)
      have hminD : ((min m D₀ : ℕ) : ℝ) ≤ D₀ := by exact_mod_cast min_le_right m D₀
      have hstep : F 1 ≤ (2 : ℝ) ^ c *
          ((B : ℝ) * F D₀ + N / B + (m : ℝ) * (B : ℝ) ^ 2 * logFactor a D₀ + (m : ℝ) * D₀ / B) :=
        hfirst.trans (by gcongr)
      have htermM : m ≤ width (widthExponent (growthExponent c b (c + b)) a) m :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
          (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (by
            unfold widthExponent
            exact Nat.one_le_two_pow))))
      have htail := scheduled_contraction_bound m c b (c + b) a m N
        (fun i => F (width (widthExponent (growthExponent c b (c + b)) a) i)) hN
        (fun i _ => profile_contraction_step m c b (c + b) a N F hbpos hN hterminal hgrid i)
        (hterminal _ htermM)
      have hBcast : (2 : ℝ) ^ b = (B : ℝ) := by simp only [B, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_add, hBcast] at htail
      refine linear_bound_from_step_coef (c := c) hC₀pos hN hcount ?_
      dsimp only [scheduleLinear, scheduleD0, b, B, D₀] at hstep htail ⊢
      simp only [div_eq_mul_inv] at hstep htail ⊢
      nlinarith only [hG, hstep, htail]
  · have : 0 ≤ scheduleLinear c a C₀ := by
      unfold scheduleLinear
      positivity
    exact (le_of_not_ge hN).trans (by positivity)

end Cslib.DataStructure.SplayTree.Geometry.Multiscale
