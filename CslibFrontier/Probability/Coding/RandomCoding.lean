/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Estimator

/-!
# Gallager's random coding bound

Fix a channel `W` from a finite input alphabet `X` to a finite output alphabet `Y`, a
distribution `P` on `X`, and a finite message set `U` of size `M`. A random encoder sends each
message to an independent `P`-distributed input. For every message `u`, every
maximum-likelihood decoder and every `ρ ∈ [0, 1]`, the decoding error probability of `u`,
averaged over the encoder, is at most
`(M - 1) ^ ρ ∑_y (∑_x P(x) W(y | x) ^ (1 / (1 + ρ))) ^ (1 + ρ)` [Roth2006], Theorem 4.21
(pp. 140–142), after [Gallager, *Information Theory and Reliable Communication*, Chapter 5].

Roth takes `X = F ^ n` and `Y = Φ ^ n` for a channel used `n` times; the bound holds for any
finite channel.

## Main results

* `Cslib.Code.sum_prod_toOuterMeasure_le_gallager`: Gallager's random coding bound,
  [Roth2006], Theorem 4.21.
* `Cslib.Code.sum_prod_toOuterMeasure_le_sum_sum_rpow`: the `ρ`-union bound it is derived from,
  before the tilt by `W(y | x) ^ (1 / (1 + ρ))`.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Notes on Chapter 4][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Real Cslib.Probability.PMF

variable {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U] [DecidableEq U]

/-- **The `ρ`-union bound for a random encoder** behind [Roth2006], Theorem 4.21 (pp. 141–142).
With the setting of `Cslib.Code.sum_prod_toOuterMeasure_le_gallager`, the probability that `u` is
decoded wrongly, averaged over the encoder, is at most
`∑_y ∑_c W(y | c) P(c) ((|U| - 1) Prob_{x ∼ P} {W(y | x) ≥ W(y | c)}) ^ ρ`. -/
theorem sum_prod_toOuterMeasure_le_sum_sum_rpow (W : X → PMF Y) (P : PMF X)
    (D : (U → X) → Y → U) (hD : ∀ (ε : U → X) (y : Y) (v : U), W (ε v) y ≤ W (ε (D ε y)) y) (u : U)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∑ ε : U → X, (Cslib.Probability.PMF.pi (fun _ : U => P) ε).toReal *
        ((W (ε u)).toOuterMeasure {y | D ε y ≠ u}).toReal ≤
      ∑ y, ∑ c, (W c y).toReal * ((P c).toReal * (((Fintype.card U : ℝ) - 1) *
        ∑ x, if (W c y).toReal ≤ (W x y).toReal then (P x).toReal else 0) ^ ρ) := by
  classical
  set p : X → ℝ := fun x => (P x).toReal
  set w : X → Y → ℝ := fun x y => (W x y).toReal
  have hp0 (x : X) : 0 ≤ p x := ENNReal.toReal_nonneg
  have hw0 (x : X) (y : Y) : 0 ≤ w x y := ENNReal.toReal_nonneg
  set prob : (U → X) → ℝ := fun ε => (Cslib.Probability.PMF.pi (fun _ : U => P) ε).toReal
  have hprob0 (ε : U → X) : 0 ≤ prob ε := ENNReal.toReal_nonneg
  -- Under the encoder law, `ε u` and `ε v` are independent and `P`-distributed.
  have hone (f : X → ℝ) : ∑ ε, prob ε * f (ε u) = ∑ x, p x * f x :=
    sum_pi_mul_eval (fun _ : U => P) u f
  have htwo {v : U} (hv : v ≠ u) (f g : X → ℝ) :
      ∑ ε, prob ε * (f (ε u) * g (ε v)) = (∑ x, p x * f x) * ∑ x, p x * g x := by
    have h := sum_pi_mul_pair (fun _ : U => P) (fun k x => if k = u then f x else g x)
      (Ne.symm hv)
    simp only [hv, ↓reduceIte] at h
    exact h
  have : Nonempty U := ⟨u⟩
  set M1 : ℝ := (Fintype.card U : ℝ) - 1
  have hM1 : 0 ≤ M1 := sub_nonneg.2 (by exact_mod_cast Fintype.card_pos (α := U))
  -- A maximum-likelihood error needs a competing message at least as likely.
  let bad (ε : U → X) (c : X) (y : Y) : Prop := ∃ v ≠ u, w c y ≤ w (ε v) y
  have herr (ε : U → X) : ((W (ε u)).toOuterMeasure {y | D ε y ≠ u}).toReal ≤
      ∑ y, w (ε u) y * if bad ε (ε u) y then 1 else 0 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine sum_le_sum fun y _ => ?_
    by_cases hy : D ε y ≠ u
    · have hb : bad ε (ε u) y :=
        ⟨D ε y, hy, ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hD ε y u)⟩
      simp [Set.mem_ofPred_eq, hy, hb, w]
    · simp only [Set.mem_ofPred_eq, hy, ite_false]
      exact mul_nonneg (hw0 _ _) (by split_ifs <;> norm_num)
  -- The error with `u ↦ c` fixed is at most `p c · min (1, (M - 1) a)`.
  set a : X → Y → ℝ := fun c y => ∑ x, if w c y ≤ w x y then p x else 0
  have haa (c : X) (y : Y) : 0 ≤ a c y := sum_nonneg fun x _ => by split_ifs <;> simp [hp0]
  have hT (c : X) (y : Y) : ∑ ε, prob ε * ((if ε u = c then 1 else 0) *
      (if bad ε c y then 1 else 0)) ≤ p c * (M1 * a c y) ^ ρ := by
    have h1 : ∑ ε, prob ε * ((if ε u = c then 1 else 0) * (if bad ε c y then 1 else 0)) ≤ p c := by
      refine le_trans ?_ ((hone fun x => if x = c then 1 else 0).trans (by simp)).le
      refine sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left ?_ (hprob0 ε)
      split_ifs <;> norm_num
    have h2 : ∑ ε, prob ε * ((if ε u = c then 1 else 0) * (if bad ε c y then 1 else 0)) ≤
        p c * (M1 * a c y) := by
      calc _ ≤ ∑ ε, prob ε * ((if ε u = c then 1 else 0) *
            ∑ v ∈ univ.erase u, if w c y ≤ w (ε v) y then 1 else 0) := by
            refine sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left ?_ (hprob0 ε)
            refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
            split_ifs with hb
            · obtain ⟨v, hv, hle⟩ := hb
              exact (single_le_sum (f := fun v => if w c y ≤ w (ε v) y then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) (mem_erase.2 ⟨hv, mem_univ v⟩)).trans_eq'
                (by simp [hle])
            · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
        _ = ∑ v ∈ univ.erase u, ∑ ε, prob ε * ((if ε u = c then 1 else 0) *
            if w c y ≤ w (ε v) y then 1 else 0) := by
            simp_rw [mul_sum]
            rw [sum_comm]
        _ = ∑ v ∈ univ.erase u, p c * a c y := sum_congr rfl fun v hv =>
            (htwo (ne_of_mem_erase hv) (fun x => if x = c then 1 else 0)
              (fun x => if w c y ≤ w x y then 1 else 0)).trans (by simp [a])
        _ = p c * (M1 * a c y) := by
            rw [sum_const, card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul,
              Nat.cast_sub Fintype.card_pos, Nat.cast_one]
            ring
    have ha0 : 0 ≤ M1 * a c y := mul_nonneg hM1 (haa c y)
    rcases le_or_gt 1 (M1 * a c y) with hs | hs
    · exact h1.trans (le_mul_of_one_le_right (hp0 c) (one_le_rpow hs hρ0))
    · exact h2.trans (mul_le_mul_of_nonneg_left (self_le_rpow_of_le_one ha0 hs.le hρ1) (hp0 c))
  -- Assemble.
  calc ∑ ε, prob ε * ((W (ε u)).toOuterMeasure {y | D ε y ≠ u}).toReal
      ≤ ∑ ε, prob ε * ∑ y, w (ε u) y * (if bad ε (ε u) y then 1 else 0) :=
        sum_le_sum fun ε _ => mul_le_mul_of_nonneg_left (herr ε) (hprob0 ε)
    _ = ∑ y, ∑ c, w c y * ∑ ε, prob ε * ((if ε u = c then 1 else 0) *
          (if bad ε c y then 1 else 0)) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun ε _ => ?_
        rw [sum_eq_single (ε u)]
        · simp only [ite_true, one_mul]
          ring
        · intro c _ hc
          simp [Ne.symm hc]
        · simp
    _ ≤ _ := sum_le_sum fun y _ => sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hT c y) (hw0 c y)

/-- **Gallager's random coding bound** [Roth2006], Theorem 4.21 (pp. 140–142). Let each message of
a finite set `U` be encoded independently by a `P`-distributed input, and let `D ε` be a
maximum-likelihood decoder for each encoder `ε`. For every message `u` and `ρ ∈ [0, 1]`, the
probability that `u` is decoded wrongly, averaged over the encoder, is at most
`(|U| - 1) ^ ρ ∑_y (∑_x P(x) W(y | x) ^ (1 / (1 + ρ))) ^ (1 + ρ)`. -/
theorem sum_prod_toOuterMeasure_le_gallager (W : X → PMF Y) (P : PMF X)
    (D : (U → X) → Y → U) (hD : ∀ (ε : U → X) (y : Y) (v : U), W (ε v) y ≤ W (ε (D ε y)) y) (u : U)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∑ ε : U → X, (Cslib.Probability.PMF.pi (fun _ : U => P) ε).toReal *
        ((W (ε u)).toOuterMeasure {y | D ε y ≠ u}).toReal ≤
      ((Fintype.card U : ℝ) - 1) ^ ρ *
        ∑ y, (∑ x, (P x).toReal * (W x y).toReal ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  classical
  set σ := 1 / (1 + ρ)
  have hσ0 : 0 < σ := by positivity
  have hσρ : 1 - σ * ρ = σ := by
    simp only [σ]
    field_simp
    ring
  set p : X → ℝ := fun x => (P x).toReal
  set w : X → Y → ℝ := fun x y => (W x y).toReal
  have hp0 (x : X) : 0 ≤ p x := ENNReal.toReal_nonneg
  have hw0 (x : X) (y : Y) : 0 ≤ w x y := ENNReal.toReal_nonneg
  have : Nonempty U := ⟨u⟩
  set M1 : ℝ := (Fintype.card U : ℝ) - 1
  have hM1 : 0 ≤ M1 := sub_nonneg.2 (by exact_mod_cast Fintype.card_pos (α := U))
  set S : Y → ℝ := fun y => ∑ x, p x * w x y ^ σ
  have hS0 (y : Y) : 0 ≤ S y := sum_nonneg fun x _ => mul_nonneg (hp0 x) (rpow_nonneg (hw0 x y) _)
  set a : X → Y → ℝ := fun c y => ∑ x, if w c y ≤ w x y then p x else 0
  have haa (c : X) (y : Y) : 0 ≤ a c y := sum_nonneg fun x _ => by split_ifs <;> simp [hp0]
  -- The tilted comparison: `a c y · w c y ^ σ ≤ S y`, and `w = w ^ σ · (w ^ σ) ^ ρ`.
  have ha (c : X) (y : Y) : a c y * w c y ^ σ ≤ S y := by
    rw [sum_mul]
    refine sum_le_sum fun x _ => ?_
    split_ifs with hle
    · exact mul_le_mul_of_nonneg_left (rpow_le_rpow (hw0 c y) hle hσ0.le) (hp0 x)
    · rw [zero_mul]
      exact mul_nonneg (hp0 x) (rpow_nonneg (hw0 x y) _)
  have hσ1 : σ + σ * ρ = 1 := by linarith
  have hterm (c : X) (y : Y) : w c y * (p c * (M1 * a c y) ^ ρ) ≤
      M1 ^ ρ * S y ^ ρ * (p c * w c y ^ σ) := by
    have hw : w c y ^ σ * (w c y ^ σ) ^ ρ = w c y := by
      rw [← rpow_mul (hw0 c y), ← rpow_add' (hw0 c y) (by rw [hσ1]; norm_num), hσ1, rpow_one]
    have hwσ := rpow_nonneg (hw0 c y) σ
    calc w c y * (p c * (M1 * a c y) ^ ρ) = p c * w c y ^ σ * (M1 * a c y * w c y ^ σ) ^ ρ := by
          rw [mul_rpow (mul_nonneg hM1 (haa c y)) hwσ]
          nth_rw 1 [← hw]
          ring
      _ ≤ p c * w c y ^ σ * (M1 * S y) ^ ρ := by
          refine mul_le_mul_of_nonneg_left (rpow_le_rpow (by have := haa c y; positivity) ?_ hρ0)
            (mul_nonneg (hp0 c) hwσ)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ha c y) hM1
      _ = _ := by
          rw [mul_rpow hM1 (hS0 y)]
          ring
  calc _ ≤ ∑ y, ∑ c, w c y * (p c * (M1 * a c y) ^ ρ) :=
        sum_prod_toOuterMeasure_le_sum_sum_rpow W P D hD u hρ0 hρ1
    _ ≤ ∑ y, ∑ c, M1 ^ ρ * S y ^ ρ * (p c * w c y ^ σ) :=
        sum_le_sum fun y _ => sum_le_sum fun c _ => hterm c y
    _ = M1 ^ ρ * ∑ y, S y ^ (1 + ρ) := by
        rw [mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [← mul_sum, rpow_add' (hS0 y) (by linarith), rpow_one]
        ring

end Cslib.Code
