/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.Algebra.Approx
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
  simp only [agreement, map_effect, sum_mul, mul_sum, map_sum, Complex.re_sum, sum_filter]
  let c (z : γ) (b : β) (a : α) :=
    (φ ((if f a = z then P.effect a else 0) * (if g b = z then Q.effect b else 0))).re
  change (∑ z, ∑ b, ∑ a, c z b a) = _
  calc
    _ = ∑ a, ∑ b, ∑ z, c z b a := by sum_ring
    _ = _ := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      have hc (z : γ) : c z b a =
          if f a = z then if g b = z then (φ (P.effect a * Q.effect b)).re else 0 else 0 := by
        dsimp only [c]
        split_ifs <;> simp
      simp only [hc, sum_ite_eq', mem_univ, ite_true, eq_comm]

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
  have hP := (P.nonneg a).isSelfAdjoint.star_eq
  have hQ := (Q.nonneg a).isSelfAdjoint.star_eq
  have hexp : star (P.effect a - Q.effect a) * (P.effect a - Q.effect a) =
      P.effect a * P.effect a + Q.effect a * Q.effect a - 2 * (P.effect a * Q.effect a) := by
    have hc := h.eq
    rw [star_sub, hP, hQ, two_mul]
    calc (P.effect a - Q.effect a) * (P.effect a - Q.effect a)
        = P.effect a * P.effect a + Q.effect a * Q.effect a -
          (P.effect a * Q.effect a + Q.effect a * P.effect a) := by noncomm_ring
      _ = _ := by rw [← hc]
  have h2 : (φ (2 * (P.effect a * Q.effect a))).re = 2 * (φ (P.effect a * Q.effect a)).re := by
    rw [two_mul, map_add, Complex.add_re, two_mul]
  rw [AlgState.norm_sq, hexp, map_sub, map_add, Complex.sub_re, Complex.add_re, h2]

omit [StarRing A] [StarOrderedRing A] [TopologicalSpace A]
  [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint]
  [StarModule ℂ A] [SelfAdjointDecompose A] in
private theorem sum_re_effect_add_sub (φ : AlgState A) (P Q : Measurement α A) :
    (∑ a, ((φ (P.effect a)).re + (φ (Q.effect a)).re -
      2 * (φ (P.effect a * Q.effect a)).re)) = 2 - 2 * agreement φ P Q := by
  change ∑ a, (P.prob φ a + Q.prob φ a - 2 * (φ (P.effect a * Q.effect a)).re) = _
  rw [sum_sub_distrib, sum_add_distrib, P.sum_prob φ, Q.sum_prob φ, ← mul_sum, agreement]; ring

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
    (∑ a, (φ (P.effect a * P.effect a)).re) ≤ 1 := by
  calc
    _ ≤ ∑ a, (φ (P.effect a)).re :=
      sum_le_sum fun a _ => φ.re_apply_mono (P.effect_mul_self_le a)
    _ = 1 := P.sum_prob φ

omit [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- Agreement is bounded by the mean of the two squared-effect masses. -/
theorem two_mul_agreement_le_sum_re_effect_sq (φ : AlgState A) (P Q : Measurement α A)
    (h : ∀ a, Commute (P.effect a) (Q.effect a)) :
    2 * agreement φ P Q ≤
      (∑ a, (φ (P.effect a * P.effect a)).re) + ∑ a, (φ (Q.effect a * Q.effect a)).re := by
  rw [agreement, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have hn := sq_nonneg (φ.norm (P.effect a - Q.effect a))
  rw [norm_sub_effect_sq φ P Q a (h a)] at hn
  linarith only [hn]

omit [TopologicalSpace A] [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] in
/-- Squared state distance between measurements satisfies a triangle bound with factor two. -/
theorem sum_norm_sub_sq_triangle (φ : AlgState A) (P Q R : Measurement α A) :
    (∑ a, φ.norm (P.effect a - R.effect a) ^ 2) ≤
      2 * ((∑ a, φ.norm (P.effect a - Q.effect a) ^ 2) +
        ∑ a, φ.norm (Q.effect a - R.effect a) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun a _ => ?_
  let X := P.effect a - Q.effect a
  let Y := Q.effect a - R.effect a
  have hXY : P.effect a - R.effect a = X + Y := by
    dsimp only [X, Y]
    abel
  exact hXY ▸ (pow_le_pow_left₀ (φ.norm_nonneg _) (φ.norm_add_le X Y) 2).trans
    (by nlinarith only [sq_nonneg (φ.norm X - φ.norm Y)])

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
  have hneg : P.effect true - Q.effect true = -(P.effect false - Q.effect false) := by
    rw [htrue P, htrue Q]; abel
  have hobs : P.observable - Q.observable = (2 : ℂ) • (P.effect false - Q.effect false) := by
    rw [observable, observable, sub_sub_sub_comm, hneg, sub_neg_eq_add, two_smul]
  have hdist := sum_norm_sub_sq_le φ P Q h
  rw [Fintype.sum_bool, hneg, φ.norm_neg] at hdist
  rw [hobs, φ.norm_smul]
  norm_num
  nlinarith

/-- The squared distance of a binary observable from the identity is bounded by
four times its true outcome probability. -/
theorem norm_observable_sub_one_sq_le (φ : AlgState A) (M : Measurement Bool A) :
    φ.norm (M.observable - 1) ^ 2 ≤ 4 * M.prob φ true := by
  have h := norm_observable_sub_sq_le φ M (const false) fun b => by cases b <;> simp [const]
  have hobs : (const false : Measurement Bool A).observable = 1 := by simp [const, observable]
  have hagree : agreement φ M (const false) = M.prob φ false := by simp [agreement, const, prob]
  rw [hobs, hagree] at h
  have htotal := M.sum_prob φ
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
  have hM : ∀ a, star (M.effect a) = M.effect a := fun a => (M.nonneg a).isSelfAdjoint.star_eq
  have hPs : ∀ a, star (P.effect a) = P.effect a := fun a => (P.nonneg a).isSelfAdjoint.star_eq
  have hq : ∀ a, star (q a) = q a := fun a => (hqs a).star_eq
  have hhs : star h = h := h0.isSelfAdjoint.star_eq
  have h1q : ∀ a, 0 ≤ 1 - q a := fun a => by
    simpa only [star_sub, star_one, hq, sub_mul, one_mul, mul_sub, mul_one, hqq, sub_self,
      sub_zero] using star_mul_self_nonneg (1 - q a)
  have hsum1 : ∑ a, M.effect a = 1 := M.sum_effect
  have hsumP : ∑ a, P.effect a = 1 := P.sum_effect
  have hφ1 : (φ 1).re = 1 := by rw [φ.map_one, Complex.one_re]
  -- Common bound: `∑_a Re φ(a_a - a_a²) = δ`.
  have hδ : ∑ a, (φ (M.effect a - M.effect a * M.effect a)).re = δ := by
    simp only [map_sub, Complex.sub_re, sum_sub_distrib]
    rw [← Complex.re_sum, ← map_sum, hsum1, hφ1]
  -- First part: `(1 - q_a) a_a`.
  have t₁ : ∀ a, star ((1 - q a) * M.effect a) * ((1 - q a) * M.effect a) ≤
      M.effect a - q a * M.effect a := fun a => by
    have hc : Commute (1 - q a) (M.effect a) := (Commute.one_left _).sub_left (hqc a)
    have hidem : (1 - q a) * (1 - q a) = 1 - q a := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hqq, sub_self, sub_zero]
    have := nonneg_mul_sub_mul_self (h1q a) (M.nonneg a) (M.effect_le_one a) hc
    have hl : star ((1 - q a) * M.effect a) * ((1 - q a) * M.effect a) =
        (1 - q a) * (M.effect a * M.effect a) := by
      rw [star_mul, star_sub, star_one, hq, hM]
      calc M.effect a * (1 - q a) * ((1 - q a) * M.effect a)
          = M.effect a * ((1 - q a) * (1 - q a)) * M.effect a := by simp only [mul_assoc]
        _ = (1 - q a) * M.effect a * M.effect a := by rw [hidem, ← hc.eq]
        _ = _ := mul_assoc _ _ _
    rw [hl, ← sub_nonneg]
    convert this using 1
    noncomm_ring
  have b₁ : ∑ a, φ.norm ((1 - q a) * M.effect a) ^ 2 ≤ δ := by
    calc ∑ a, φ.norm ((1 - q a) * M.effect a) ^ 2
        ≤ ∑ a, (φ (M.effect a - q a * M.effect a)).re :=
          sum_le_sum fun a _ => φ.norm_sq_le_of_star_mul_le (t₁ a)
      _ = 1 - (φ (∑ a, q a * M.effect a)).re := by
          simp only [map_sub, Complex.sub_re, sum_sub_distrib, ← Complex.re_sum, ← map_sum,
            hsum1, hφ1]
      _ ≤ δ := by linarith
  -- `(h - 1)² ≤ 1 - h²`, from `h² ≤ h`.
  have hle : (h - 1) * (h - 1) ≤ 1 - h * h := by
    have hsq : h * h ≤ h := mul_self_le_self_of_nonneg_of_le_one h0 h1
    rw [← sub_nonneg]
    have : 1 - h * h - (h - 1) * (h - 1) = 2 * (h - h * h) := by noncomm_ring
    rw [this, two_mul]
    exact add_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hsq)
  -- Third part: `p_a (h - 1)`.
  have b₃ : ∑ a, φ.norm (P.effect a * (h - 1)) ^ 2 ≤ δ := by
    calc ∑ a, φ.norm (P.effect a * (h - 1)) ^ 2
        = ∑ a, (φ ((h - 1) * P.effect a * (h - 1))).re := by
          refine sum_congr rfl fun a _ => ?_
          rw [AlgState.norm_sq, star_mul, star_sub, star_one, hhs, hPs, mul_assoc,
            ← mul_assoc (P.effect a), hP a, ← mul_assoc]
      _ = (φ ((h - 1) * (h - 1))).re := by
          rw [← Complex.re_sum, ← map_sum, ← sum_mul, ← mul_sum, hsumP, mul_one]
      _ ≤ (φ (1 - h * h)).re := φ.re_apply_mono hle
      _ ≤ δ := by
          rw [map_sub, Complex.sub_re, hφ1, hh]
          linarith
  -- Second part: `(h - 1) p_a h`.
  have b₂ : ∑ a, φ.norm ((h - 1) * P.effect a * h) ^ 2 ≤ δ := by
    have t₂ : ∀ a, star ((h - 1) * P.effect a * h) * ((h - 1) * P.effect a * h) ≤
        M.effect a - M.effect a * M.effect a := fun a => by
      have hconj := star_left_conjugate_le_conjugate hle (P.effect a * h)
      have hlhs : star ((h - 1) * P.effect a * h) * ((h - 1) * P.effect a * h) =
          star (P.effect a * h) * ((h - 1) * (h - 1)) * (P.effect a * h) := by
        rw [star_mul, star_mul, star_mul, star_sub, star_one, hhs, hPs]
        noncomm_ring
      have hrhs : star (P.effect a * h) * (1 - h * h) * (P.effect a * h) =
          q a * M.effect a - q a * M.effect a * (q a * M.effect a) := by
        rw [star_mul, hhs, hPs]
        calc h * P.effect a * (1 - h * h) * (P.effect a * h)
            = h * (P.effect a * P.effect a) * h - h * P.effect a * h * (h * P.effect a * h) := by
              noncomm_ring
          _ = _ := by rw [hP a, hp a]
      have hqa : q a * M.effect a * (q a * M.effect a) = q a * (M.effect a * M.effect a) := by
        rw [mul_assoc, ← mul_assoc (M.effect a), ← (hqc a).eq, mul_assoc, ← mul_assoc, hqq]
      have hfin : q a * M.effect a - q a * (M.effect a * M.effect a) ≤
          M.effect a - M.effect a * M.effect a := by
        rw [← sub_nonneg]
        convert nonneg_mul_sub_mul_self (h1q a) (M.nonneg a) (M.effect_le_one a)
          ((Commute.one_left _).sub_left (hqc a)) using 1
        noncomm_ring
      rw [hlhs]
      exact (hconj.trans_eq (by rw [hrhs, hqa])).trans hfin
    calc ∑ a, φ.norm ((h - 1) * P.effect a * h) ^ 2
        ≤ ∑ a, (φ (M.effect a - M.effect a * M.effect a)).re :=
          sum_le_sum fun a _ => φ.norm_sq_le_of_star_mul_le (t₂ a)
      _ = δ := hδ
  -- Assemble: `a_a - p_a` is the sum of the three parts.
  have hsplit : ∀ a, M.effect a - P.effect a =
      (1 - q a) * M.effect a + (h - 1) * P.effect a * h + P.effect a * (h - 1) := fun a => by
    have := hp a
    calc M.effect a - P.effect a = M.effect a - q a * M.effect a + (h * P.effect a * h -
        P.effect a) := by rw [this]; abel
      _ = _ := by noncomm_ring
  have hpt : ∀ a, φ.norm (M.effect a - P.effect a) ^ 2 ≤
      3 * (φ.norm ((1 - q a) * M.effect a) ^ 2 + φ.norm ((h - 1) * P.effect a * h) ^ 2 +
        φ.norm (P.effect a * (h - 1)) ^ 2) := fun a => by
    rw [hsplit]
    have t₁ := φ.norm_add_le ((1 - q a) * M.effect a) ((h - 1) * P.effect a * h)
    have t₂ := φ.norm_add_le ((1 - q a) * M.effect a + (h - 1) * P.effect a * h)
      (P.effect a * (h - 1))
    exact sq_le_three_mul_of_le_add (φ.norm_nonneg _) (t₂.trans (by linarith))
  calc ∑ a, φ.norm (M.effect a - P.effect a) ^ 2
      ≤ ∑ a, 3 * (φ.norm ((1 - q a) * M.effect a) ^ 2 + φ.norm ((h - 1) * P.effect a * h) ^ 2 +
        φ.norm (P.effect a * (h - 1)) ^ 2) := sum_le_sum fun a _ => hpt a
    _ = 3 * (∑ a, φ.norm ((1 - q a) * M.effect a) ^ 2 +
        ∑ a, φ.norm ((h - 1) * P.effect a * h) ^ 2 + ∑ a, φ.norm (P.effect a * (h - 1)) ^ 2) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ 3 * (δ + δ + δ) := by gcongr
    _ = 9 * δ := by ring

end Measurement

end Cslib.Quantum
