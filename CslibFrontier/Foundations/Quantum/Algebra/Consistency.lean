/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.Measurement
import CslibFrontier.Tactic.SumRing

/-!
# Consistent measurements are close

Two measurements `P` and `Q` with the same outcomes whose effects commute, typically the
measurements of two provers, can be performed jointly in a state `φ`; they *agree* with
probability `∑_a Re φ(P_a Q_a)` (`Cslib.Quantum.Measurement.agreement`). Consistency is the basic
test of nonlocal games: ask both provers the same question and check that the answers agree.

When they agree with probability `1 - ε`, their effects are close in the state:
`∑_a ‖P_a - Q_a‖²_φ ≤ 2ε` (`Cslib.Quantum.Measurement.sum_norm_sub_sq_le`), for arbitrary
measurements, not only projective ones. The reason is that an effect `0 ≤ E ≤ 1` satisfies
`E² ≤ E` (`Cslib.Quantum.Measurement.effect_mul_self_le`), so
`‖P_a - Q_a‖² = φ(P_a²) + φ(Q_a²) - 2 φ(P_a Q_a) ≤ φ(P_a) + φ(Q_a) - 2 φ(P_a Q_a)`, and summing
over `a` gives `2 - 2(1 - ε)`. This is the step "consistency implies closeness" of rigidity
arguments [Ji, Natarajan, Vidick, Wright and Yuen, §5.2, Fact 5.18(1)][JNVWY2020].

## Main definitions

* `Cslib.Quantum.Measurement.agreement`: the probability that two measurements agree.

## Main results

* `Cslib.Quantum.Measurement.effect_mul_self_le`: `E² ≤ E` for an effect.
* `Cslib.Quantum.Measurement.sum_norm_sub_sq_le`: consistency implies closeness.
* `Cslib.Quantum.Measurement.sum_norm_sub_sq_le_of_dilation`: the orthogonalization estimate of
  [de la Salle, Theorem 1.2][delaSalle2022].

## References

* [Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP* = RE*][JNVWY2020]
* [M. de la Salle, *Orthogonalization of positive operator valued measures*][delaSalle2022]
-/

@[expose] public section

namespace Cslib.Quantum.Measurement

open Finset

variable {α A : Type*} [Fintype α] [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]
  [Algebra ℂ A]

/-- The real overlap `∑_a Re φ(P_a Q_a)` of `P` and `Q` in state `φ`. It is the probability
of equal outcomes for commuting measurements. Without commutation it may be negative. -/
noncomputable def agreement (φ : AlgState A) (P Q : Measurement α A) : ℝ :=
  ∑ a, (φ (P.effect a * Q.effect a)).re

omit [StarRing A] [StarOrderedRing A] in
/-- Exchanging the roles of commuting effects leaves their agreement unchanged. -/
theorem agreement_comm (φ : AlgState A) (P Q : Measurement α A)
    (h : ∀ a, Commute (P.effect a) (Q.effect a)) : agreement φ P Q = agreement φ Q P :=
  sum_congr rfl fun a _ => congrArg (fun x => (φ x).re) (h a).eq

omit [StarRing A] [StarOrderedRing A] in
/-- Agreement of two postprocessed measurements sums exactly the joint coefficients whose
decoded outcomes match. -/
theorem agreement_map_map {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    [IsOrderedAddMonoid A] (φ : AlgState A) (P : Measurement α A) (Q : Measurement β A)
    (f : α → γ) (g : β → γ) :
    agreement φ (P.map f) (Q.map g) =
      ∑ a, ∑ b, if f a = g b then (φ (P.effect a * Q.effect b)).re else 0 := by
  have hc (z : γ) (a : α) (b : β) :
      (φ ((if f a = z then P.effect a else 0) * (if g b = z then Q.effect b else 0))).re =
        if f a = z then if g b = z then (φ (P.effect a * Q.effect b)).re else 0 else 0 := by
    split_ifs <;> simp
  simp only [agreement, map_effect, sum_mul, mul_sum, map_sum, Complex.re_sum, sum_filter, hc]
  calc
    _ = ∑ a, ∑ b, ∑ z, if f a = z then
        if g b = z then (φ (P.effect a * Q.effect b)).re else 0 else 0 := by sum_ring
    _ = _ := by simp only [sum_ite_eq', mem_univ, ite_true, eq_comm]

omit [StarRing A] [StarOrderedRing A] in
/-- If only the first measurement is postprocessed, the second outcome is determined
by the image of the first outcome under the relabeling. -/
theorem agreement_map_left {β : Type*} [Fintype β] [DecidableEq β] [IsOrderedAddMonoid A]
    (φ : AlgState A) (P : Measurement α A) (Q : Measurement β A) (f : α → β) :
    agreement φ (P.map f) Q = ∑ a, (φ (P.effect a * Q.effect (f a))).re := by
  rw [← Q.map_id, agreement_map_map]
  simp

omit [StarRing A] [StarOrderedRing A] in
/-- The total joint mass of two complete measurements is one. -/
theorem sum_re_effect_mul_effect {β : Type*} [Fintype β]
    (φ : AlgState A) (P : Measurement α A) (Q : Measurement β A) :
    (∑ a, ∑ b, (φ (P.effect a * Q.effect b)).re) = 1 := by
  simp only [← Complex.re_sum, ← map_sum, ← mul_sum, Q.sum_effect, mul_one, P.sum_effect,
    φ.map_one, Complex.one_re]

variable [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- The agreement of commuting measurements is at most their total joint mass. -/
theorem agreement_le_one (φ : AlgState A) (P Q : Measurement α A)
    (h : ∀ a b, Commute (P.effect a) (Q.effect b)) : agreement φ P Q ≤ 1 := by
  calc
    _ ≤ ∑ a, ∑ b, (φ (P.effect a * Q.effect b)).re := by
      unfold agreement
      exact sum_le_sum fun a _ => single_le_sum
        (fun b _ => φ.re_apply_nonneg ((h a b).mul_nonneg (P.nonneg a) (Q.nonneg b))) (mem_univ a)
    _ = _ := sum_re_effect_mul_effect φ P Q

/-- An element between `0` and `1` satisfies `e² ≤ e`. -/
theorem _root_.Cslib.Quantum.mul_self_le_self_of_nonneg_of_le_one {e : A} (h0 : 0 ≤ e)
    (h1 : e ≤ 1) : e * e ≤ e := by
  simpa [mul_sub, sub_nonneg] using Commute.mul_nonneg h0 (sub_nonneg.mpr h1)
    ((Commute.one_right _).sub_right (.refl _))

/-- An effect satisfies `E² ≤ E`. -/
theorem effect_mul_self_le (P : Measurement α A) (a : α) :
    P.effect a * P.effect a ≤ P.effect a :=
  mul_self_le_self_of_nonneg_of_le_one (P.nonneg a) (P.effect_le_one a)

variable [StarModule ℂ A] [SelfAdjointDecompose A]

omit [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
private theorem norm_sub_effect_sq (φ : AlgState A) (P Q : Measurement α A)
    (a : α) (h : Commute (P.effect a) (Q.effect a)) :
    φ.norm (P.effect a - Q.effect a) ^ 2 =
      (φ (P.effect a * P.effect a)).re + (φ (Q.effect a * Q.effect a)).re -
        2 * (φ (P.effect a * Q.effect a)).re := by
  have he := norm_sub_sq (𝕜 := ℂ) (φ.toPreGNS (Q.effect a)) (φ.toPreGNS (P.effect a))
  rw [← map_sub, AlgState.inner_toPreGNS, RCLike.re_to_complex] at he
  change φ.norm (Q.effect a - P.effect a) ^ 2 =
    φ.norm (Q.effect a) ^ 2 - 2 * (φ (star (Q.effect a) * P.effect a)).re +
      φ.norm (P.effect a) ^ 2 at he
  rw [φ.norm_sub_comm, AlgState.norm_sq φ (Q.effect a), AlgState.norm_sq φ (P.effect a),
    (P.nonneg a).isSelfAdjoint.star_eq, (Q.nonneg a).isSelfAdjoint.star_eq, ← h.eq] at he
  linarith only [he]

omit [StarRing A] [StarOrderedRing A] [TopologicalSpace A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [StarModule ℂ A] [SelfAdjointDecompose A] in
private theorem sum_re_effect_add_sub (φ : AlgState A) (P Q : Measurement α A) :
    (∑ a, ((φ (P.effect a)).re + (φ (Q.effect a)).re -
      2 * (φ (P.effect a * Q.effect a)).re)) = 2 - 2 * agreement φ P Q := by
  change ∑ a, (P.prob φ a + Q.prob φ a - 2 * (φ (P.effect a * Q.effect a)).re) = _
  rw [sum_sub_distrib, sum_add_distrib, P.sum_prob φ, Q.sum_prob φ, ← mul_sum, agreement]
  ring

omit [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- For commuting projective measurements the squared distance is twice the disagreement. -/
theorem sum_norm_sub_sq_eq_of_isProjective (φ : AlgState A) (P Q : Measurement α A)
    (h : ∀ a, Commute (P.effect a) (Q.effect a)) (hP : P.IsProjective) (hQ : Q.IsProjective) :
    ∑ a, φ.norm (P.effect a - Q.effect a) ^ 2 = 2 - 2 * agreement φ P Q := by
  rw [← sum_re_effect_add_sub]
  exact sum_congr rfl fun a _ => by rw [norm_sub_effect_sq φ P Q a (h a), hP a, hQ a]

/-- **Consistency implies closeness**: if the effects of `P` and `Q` commute, then
`∑_a ‖P_a - Q_a‖²_φ ≤ 2 - 2 · agreement`. -/
theorem sum_norm_sub_sq_le (φ : AlgState A) (P Q : Measurement α A)
    (h : ∀ a, Commute (P.effect a) (Q.effect a)) :
    ∑ a, φ.norm (P.effect a - Q.effect a) ^ 2 ≤ 2 - 2 * agreement φ P Q := by
  rw [← sum_re_effect_add_sub]
  refine sum_le_sum fun a _ => ?_
  rw [norm_sub_effect_sq φ P Q a (h a)]
  linarith only [φ.re_apply_mono (P.effect_mul_self_le a),
    φ.re_apply_mono (Q.effect_mul_self_le a)]

omit [StarModule ℂ A] [SelfAdjointDecompose A] in
/-- The sum of the squared effects of a measurement has state mass at most one. -/
theorem sum_re_effect_sq_le_one (φ : AlgState A) (P : Measurement α A) :
    (∑ a, (φ (P.effect a * P.effect a)).re) ≤ 1 :=
  (sum_le_sum fun a _ => φ.re_apply_mono (P.effect_mul_self_le a)).trans_eq (P.sum_prob φ)

omit [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- Agreement is bounded by the mean of the two squared-effect masses. -/
theorem two_mul_agreement_le_sum_re_effect_sq (φ : AlgState A) (P Q : Measurement α A)
    (h : ∀ a, Commute (P.effect a) (Q.effect a)) :
    2 * agreement φ P Q ≤
      (∑ a, (φ (P.effect a * P.effect a)).re) + ∑ a, (φ (Q.effect a * Q.effect a)).re := by
  rw [agreement, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  linarith only [sq_nonneg (φ.norm (P.effect a - Q.effect a)), norm_sub_effect_sq φ P Q a (h a)]

omit [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- Squared state distance between measurements satisfies a triangle bound with factor two. -/
theorem sum_norm_sub_sq_triangle (φ : AlgState A) (P Q R : Measurement α A) :
    (∑ a, φ.norm (P.effect a - R.effect a) ^ 2) ≤
      2 * ((∑ a, φ.norm (P.effect a - Q.effect a) ^ 2) +
        ∑ a, φ.norm (Q.effect a - R.effect a) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h := φ.norm_add_le (P.effect a - Q.effect a) (Q.effect a - R.effect a)
  rw [sub_add_sub_cancel] at h
  nlinarith only [pow_le_pow_left₀ (φ.norm_nonneg _) h 2,
    sq_nonneg (φ.norm (P.effect a - Q.effect a) - φ.norm (Q.effect a - R.effect a))]

/-- Measurements that agree with probability at least `1 - ε` have effects that are close in
the state: `∑_a ‖P_a - Q_a‖²_φ ≤ 2ε`. -/
theorem sum_norm_sub_sq_le_of_agreement (φ : AlgState A) (P Q : Measurement α A)
    (h : ∀ a, Commute (P.effect a) (Q.effect a)) {ε : ℝ} (hε : 1 - ε ≤ agreement φ P Q) :
    ∑ a, φ.norm (P.effect a - Q.effect a) ^ 2 ≤ 2 * ε := by
  linarith [sum_norm_sub_sq_le φ P Q h]

/-- If two binary measurements have commuting effects, the squared distance between their
observables is at most four times the probability that they disagree. -/
theorem norm_observable_sub_sq_le (φ : AlgState A) (P Q : Measurement Bool A)
    (h : ∀ a, Commute (P.effect a) (Q.effect a)) :
    φ.norm (P.observable - Q.observable) ^ 2 ≤ 4 * (1 - agreement φ P Q) := by
  have htrue (M : Measurement Bool A) : M.effect true = 1 - M.effect false :=
    eq_sub_of_add_eq (Fintype.sum_bool M.effect ▸ M.sum_effect)
  have hobs : P.observable - Q.observable = (2 : ℂ) • (P.effect false - Q.effect false) := by
    rw [observable_eq, observable_eq, two_smul, two_mul, two_mul]
    abel
  have hdist := sum_norm_sub_sq_le φ P Q h
  rw [Fintype.sum_bool, htrue P, htrue Q, sub_sub_sub_cancel_left, φ.norm_sub_comm] at hdist
  rw [hobs, φ.norm_smul]
  norm_num
  linarith

/-- The squared distance of a binary observable from the identity is bounded by
four times its true outcome probability. -/
theorem norm_observable_sub_one_sq_le (φ : AlgState A) (M : Measurement Bool A) :
    φ.norm (M.observable - 1) ^ 2 ≤ 4 * M.prob φ true := by
  have h := norm_observable_sub_sq_le φ M (const false) fun b => by cases b <;> simp [const]
  have htotal := M.sum_prob φ
  rw [show (const false : Measurement Bool A).observable = 1 by simp [const, observable],
    show agreement φ M (const false) = M.prob φ false by simp [agreement, const, prob]] at h
  rw [Fintype.sum_bool] at htotal
  linarith

end Cslib.Quantum.Measurement

end

public section

namespace Cslib.Quantum

open Finset

variable {α A : Type*} [Fintype α] [Ring A] [StarRing A] [PartialOrder A] [StarOrderedRing A]
  [Algebra ℂ A] [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]

/-- `x (1 - x) ≥ 0` sandwiched by a commuting `0 ≤ c`. -/
private theorem nonneg_mul_sub_mul_self {c x : A} (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hcx : Commute c x) : 0 ≤ c * (x - x * x) :=
  Commute.mul_nonneg hc (sub_nonneg.mpr (mul_self_le_self_of_nonneg_of_le_one hx0 hx1))
    (hcx.sub_right (hcx.mul_right hcx))

/-- `n ≤ x + y + z` with `0 ≤ n` gives `n² ≤ 3 (x² + y² + z²)`. -/
private theorem sq_le_three_mul_of_le_add {n x y z : ℝ} (hn : 0 ≤ n) (h : n ≤ x + y + z) :
    n ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [pow_le_pow_left₀ hn h 2, sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

variable [StarModule ℂ A] [SelfAdjointDecompose A]

namespace Measurement

/-- **The orthogonalization estimate** [de la Salle, §3][delaSalle2022]: given projections `q_a`
commuting with the effects `a_a` of a measurement, a projective measurement `p` and `0 ≤ h ≤ 1`
with `h² = ∑_a q_a a_a`, `h p_a h = q_a a_a` and `φ(∑_a a_a²) ≤ φ(∑_a q_a a_a)`, the measurement is
close to `p` in the state: `∑_a ‖a_a - p_a‖²_φ ≤ 9 (1 - φ(∑_a a_a²))`. -/
theorem sum_norm_sub_sq_le_of_dilation (φ : AlgState A) (M P : Measurement α A)
    (hP : P.IsProjective) (q : α → A) (hqq : ∀ a, q a * q a = q a)
    (hqs : ∀ a, IsSelfAdjoint (q a)) (hqc : ∀ a, Commute (q a) (M.effect a)) {h : A}
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (hh : h * h = ∑ a, q a * M.effect a)
    (hp : ∀ a, h * P.effect a * h = q a * M.effect a)
    (hsel : ∑ a, (φ (M.effect a * M.effect a)).re ≤ (φ (∑ a, q a * M.effect a)).re) :
    ∑ a, φ.norm (M.effect a - P.effect a) ^ 2 ≤
      9 * (1 - ∑ a, (φ (M.effect a * M.effect a)).re) := by
  set δ := 1 - ∑ a, (φ (M.effect a * M.effect a)).re
  have hM (a : α) : star (M.effect a) = M.effect a := (M.nonneg a).isSelfAdjoint.star_eq
  have hPs (a : α) : star (P.effect a) = P.effect a := (P.nonneg a).isSelfAdjoint.star_eq
  have hq (a : α) : star (q a) = q a := (hqs a).star_eq
  have hhs : star h = h := h0.isSelfAdjoint.star_eq
  have h1q (a : α) : 0 ≤ 1 - q a := by
    simpa only [star_sub, star_one, hq, sub_mul, one_mul, mul_sub, mul_one, hqq, sub_self,
      sub_zero] using star_mul_self_nonneg (1 - q a)
  have h1q_mul (a : α) : 0 ≤ (1 - q a) * (M.effect a - M.effect a * M.effect a) :=
    nonneg_mul_sub_mul_self (h1q a) (M.nonneg a) (M.effect_le_one a)
      ((Commute.one_left _).sub_left (hqc a))
  have b₁ : ∑ a, φ.norm ((1 - q a) * M.effect a) ^ 2 ≤ δ := by
    have t₁ (a : α) : star ((1 - q a) * M.effect a) * ((1 - q a) * M.effect a) ≤
        M.effect a - q a * M.effect a := by
      have hidem : (1 - q a) * (1 - q a) = 1 - q a := by
        rw [sub_mul, one_mul, mul_sub, mul_one, hqq, sub_self, sub_zero]
      have hl : star ((1 - q a) * M.effect a) * ((1 - q a) * M.effect a) =
          (1 - q a) * (M.effect a * M.effect a) := by
        rw [star_mul, star_sub, star_one, hq, hM, mul_assoc, ← mul_assoc (1 - q a), hidem,
          ← mul_assoc, ← ((Commute.one_left _).sub_left (hqc a)).eq, mul_assoc]
      rw [hl, ← sub_nonneg]
      convert h1q_mul a using 1
      noncomm_ring
    refine (sum_le_sum fun a _ => φ.norm_sq_le_of_star_mul_le (t₁ a)).trans ?_
    simp only [map_sub, Complex.sub_re, sum_sub_distrib, ← Complex.re_sum, ← map_sum,
      M.sum_effect, φ.map_one, Complex.one_re]
    linarith
  have hle : (h - 1) * (h - 1) ≤ 1 - h * h := by
    have hsq := sub_nonneg.mpr (mul_self_le_self_of_nonneg_of_le_one h0 h1)
    rw [← sub_nonneg, show 1 - h * h - (h - 1) * (h - 1) = (h - h * h) + (h - h * h) by
      noncomm_ring]
    exact add_nonneg hsq hsq
  have b₃ : ∑ a, φ.norm (P.effect a * (h - 1)) ^ 2 ≤ δ := by
    have heq (a : α) : φ.norm (P.effect a * (h - 1)) ^ 2 =
        (φ ((h - 1) * P.effect a * (h - 1))).re := by
      rw [AlgState.norm_sq, star_mul, star_sub, star_one, hhs, hPs, mul_assoc,
        ← mul_assoc (P.effect a), hP a, ← mul_assoc]
    simp only [heq, ← Complex.re_sum, ← map_sum, ← sum_mul, ← mul_sum, P.sum_effect, mul_one]
    refine (φ.re_apply_mono hle).trans ?_
    rw [map_sub, Complex.sub_re, φ.map_one, Complex.one_re, hh]
    linarith
  have b₂ : ∑ a, φ.norm ((h - 1) * P.effect a * h) ^ 2 ≤ δ := by
    have t₂ (a : α) : star ((h - 1) * P.effect a * h) * ((h - 1) * P.effect a * h) ≤
        M.effect a - M.effect a * M.effect a := by
      have hconj := star_left_conjugate_le_conjugate hle (P.effect a * h)
      have hlhs : star ((h - 1) * P.effect a * h) * ((h - 1) * P.effect a * h) =
          star (P.effect a * h) * ((h - 1) * (h - 1)) * (P.effect a * h) := by
        rw [star_mul, star_mul, star_mul, star_sub, star_one, hhs, hPs]
        noncomm_ring
      have hrhs : star (P.effect a * h) * (1 - h * h) * (P.effect a * h) =
          q a * M.effect a - q a * (M.effect a * M.effect a) := by
        rw [star_mul, hhs, hPs,
          show h * P.effect a * (1 - h * h) * (P.effect a * h) =
            h * (P.effect a * P.effect a) * h - h * P.effect a * h * (h * P.effect a * h) by
              noncomm_ring,
          hP a, hp a, mul_assoc (q a), ← mul_assoc (M.effect a), ← (hqc a).eq, mul_assoc,
          ← mul_assoc (q a), hqq]
      rw [hlhs]
      refine (hconj.trans_eq hrhs).trans (sub_nonneg.mp ?_)
      convert h1q_mul a using 1
      noncomm_ring
    refine (sum_le_sum fun a _ => φ.norm_sq_le_of_star_mul_le (t₂ a)).trans_eq ?_
    simp only [map_sub, Complex.sub_re, sum_sub_distrib, ← Complex.re_sum, ← map_sum,
      M.sum_effect, φ.map_one, Complex.one_re, δ]
  have hpt (a : α) : φ.norm (M.effect a - P.effect a) ^ 2 ≤
      3 * (φ.norm ((1 - q a) * M.effect a) ^ 2 + φ.norm ((h - 1) * P.effect a * h) ^ 2 +
        φ.norm (P.effect a * (h - 1)) ^ 2) := by
    have hsplit : M.effect a - P.effect a =
        (1 - q a) * M.effect a + (h - 1) * P.effect a * h + P.effect a * (h - 1) := by
      rw [sub_mul, one_mul, ← hp a]
      noncomm_ring
    rw [hsplit]
    exact sq_le_three_mul_of_le_add (φ.norm_nonneg _)
      ((φ.norm_add_le ((1 - q a) * M.effect a + (h - 1) * P.effect a * h) _).trans
        (add_le_add (φ.norm_add_le _ _) le_rfl))
  refine (sum_le_sum fun a _ => hpt a).trans ?_
  simp only [← mul_sum, sum_add_distrib]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add b₁ b₂) b₃) (by norm_num)).trans_eq
    (by ring)

end Measurement

end Cslib.Quantum
