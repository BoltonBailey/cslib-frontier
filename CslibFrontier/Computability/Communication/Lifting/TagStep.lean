/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.TagRecords
public import CslibFrontier.Foundations.Data.Finset.Expect
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import CslibFrontier.Foundations.Data.Finset.Variance
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One step of the reveal inequality

A revealed pair of independently tagged bits shares only a single random tag
with the probe. This allows a reverse fourth-moment bound with an error depending
only on the fluctuations of the function of the revealed pair.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

/-- Average a tag by independently averaging its position and value. -/
theorem Tag.expect_eq (g : Tag → ℝ) : (𝔼 t, g t) = 𝔼 j, 𝔼 b, g ⟨j, b⟩ := by
  rw [← Fintype.expect_prod_type (fun p : Fin 4 × Bool => g ⟨p.1, p.2⟩)]
  exact Fintype.expect_equiv Tag.equivProd _ _ fun _ => rfl

private theorem expect_probe (g : Probe → ℝ) : (𝔼 v, g v) = 𝔼 i, 𝔼 t, g ⟨i, t⟩ := by
  rw [← Fintype.expect_prod_type (fun p : Bool × Tag => g ⟨p.1, p.2⟩)]
  exact Fintype.expect_equiv Probe.equivProd _ _ fun _ => rfl

private theorem reveal_pair (h : Tag → Tag → ℝ) :
    (𝔼 u : Reveal, h (u false) (u true)) = 𝔼 x, 𝔼 y, h x y := by
  rw [← Fintype.expect_prod_type (fun p : Tag × Tag => h p.1 p.2)]
  exact Fintype.expect_equiv (Equiv.boolArrowEquivProd Tag) _ _ (fun _ => rfl)

private theorem probe_mean (g : Probe → ℝ) :
    (𝔼 u : Reveal, 𝔼 b : Bool, g ⟨b, u b⟩) = 𝔼 v, g v := by
  simp only [expect_probe g, Fintype.expect_bool, ← expect_div, expect_add_distrib]
  rw [reveal_pair (fun x _ => g ⟨false, x⟩), reveal_pair (fun _ y => g ⟨true, y⟩)]
  simp only [Fintype.expect_const]

-- The cross term of the two independent tags is nonpositive after centering.
-- Completing the square pointwise leaves only this cross term to average.
private theorem probe_quadratic (x : Reveal → ℝ) (y : Probe → ℝ)
    (hy : (𝔼 v, y v) = 0) :
    0 ≤ 𝔼 u : Reveal, 𝔼 b : Bool, ((15 / 2 : ℝ) * (x u + y ⟨b, u b⟩) ^ 2 -
        (21 / 10 : ℝ) * ((x u) ^ 2 + y ⟨b, u b⟩ ^ 2)) := by
  have hc : (𝔼 u : Reveal, y ⟨false, u false⟩ * y ⟨true, u true⟩) ≤ 0 := by
    rw [expect_probe, Fintype.expect_bool] at hy
    rw [reveal_pair (fun x z => y ⟨false, x⟩ * y ⟨true, z⟩)]
    simp only [← mul_expect, ← expect_mul]
    rw [show (𝔼 x, y ⟨true, x⟩) = -(𝔼 x, y ⟨false, x⟩) by linarith]
    nlinarith only [sq_nonneg (𝔼 x, y ⟨false, x⟩)]
  refine (mul_nonneg_of_nonpos_of_nonpos (by norm_num : (-27 / 5 : ℝ) ≤ 0) hc).trans ?_
  rw [mul_expect]
  refine expect_le_expect fun u _ => ?_
  rw [Fintype.expect_bool]
  linarith only [sq_nonneg (36 * x u + 25 * (y ⟨false, u false⟩ + y ⟨true, u true⟩)),
    sq_nonneg (y ⟨false, u false⟩ + y ⟨true, u true⟩)]

private theorem fourth_lower (p t : ℝ) (hp : 0 ≤ p) (ht : -p / 8 ≤ t) :
    p ^ 4 + 4 * p ^ 3 * t + 11 / 2 * p ^ 2 * t ^ 2 ≤ (p + t) ^ 4 := by
  have h := mul_nonneg (show 0 ≤ p / 2 + 4 * t by linarith)
    (mul_nonneg hp (sq_nonneg t))
  linarith only [h, show 0 ≤ t ^ 4 by positivity]

private theorem small_fluctuations {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ a / 256) (hy : |y| ≤ b / 256) :
    (a * b) ^ 4 + 4 * (a * b) ^ 3 * (b * x + a * y) +
      (a * b) ^ 2 * (15 / 2 * (b * x + a * y) ^ 2 -
        21 / 10 * ((b * x) ^ 2 + (a * y) ^ 2)) ≤
      (a + x) ^ 4 * (b + y) ^ 4 := by
  have hx₀ : -a / 256 ≤ x := by linarith [(abs_le.mp hx).1]
  have hy₀ : -b / 256 ≤ y := by linarith [(abs_le.mp hy).1]
  have ht : -(a * b) / 8 ≤ b * x + a * y + x * y := by
    have h := mul_nonneg (show 0 ≤ x + a / 256 by linarith)
      (show 0 ≤ y + b / 256 by linarith)
    linarith only [h, mul_le_mul_of_nonneg_left hx₀ hb,
      mul_le_mul_of_nonneg_left hy₀ ha, mul_nonneg ha hb]
  have hq : (b * x + a * y) ^ 2 - 1 / 100 * ((b * x) ^ 2 + (a * y) ^ 2) ≤
      (b * x + a * y + x * y) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hx₀ (show 0 ≤ a * y ^ 2 by positivity),
      mul_le_mul_of_nonneg_left hy₀ (show 0 ≤ b * x ^ 2 by positivity),
      sq_nonneg (b * x), sq_nonneg (a * y), sq_nonneg (x * y)]
  rw [← mul_pow, show (a + x) * (b + y) = a * b + (b * x + a * y + x * y) by ring]
  apply le_trans _ (fourth_lower _ _ (mul_nonneg ha hb) ht)
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg (a * b)),
    sq_nonneg (a * b * (b * x)), sq_nonneg (a * b * (a * y))]

private theorem local_step (f : Reveal → ℝ) (g : Probe → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : (𝔼 u, f u) = a) (hgb : (𝔼 v, g v) = b)
    (hf : ∀ u, |f u - a| ≤ a / 256) (hg : ∀ v, |g v - b| ≤ b / 256) :
    a ^ 4 * b ^ 4 ≤ 𝔼 u : Reveal, 𝔼 i : Bool, f u ^ 4 * g ⟨i, u i⟩ ^ 4 := by
  let x (u : Reveal) := b * (f u - a)
  let y (v : Probe) := a * (g v - b)
  have hym : (𝔼 v, y v) = 0 := by
    simp only [y, ← mul_expect, expect_sub_distrib, Fintype.expect_const, hgb, sub_self, mul_zero]
  let q (u : Reveal) (i : Bool) :=
    15 / 2 * (x u + y ⟨i, u i⟩) ^ 2 - 21 / 10 * ((x u) ^ 2 + y ⟨i, u i⟩ ^ 2)
  have hxm : (𝔼 u, x u) = 0 := by
    simp only [x, ← mul_expect, expect_sub_distrib, Fintype.expect_const, hfa, sub_self, mul_zero]
  refine le_trans (b := 𝔼 u, 𝔼 i, ((a * b) ^ 4 + 4 * (a * b) ^ 3 * (x u + y ⟨i, u i⟩) +
    (a * b) ^ 2 * q u i)) ?_ (expect_le_expect fun u _ => expect_le_expect fun i _ => ?_)
  · simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, probe_mean y, hym,
      add_zero, hxm, mul_zero, mul_pow]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (probe_quadratic x y hym))
  · simpa only [add_sub_cancel] using small_fluctuations ha hb (hf u) (hg ⟨i, u i⟩)

private theorem probe_large {f : Reveal → ℝ} {g : Probe → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hgb : (𝔼 v, g v) = b)
    (hf : ∀ u, |f u - a| ≤ a / 2 ^ 32)
    {v : Probe} (hv : b / 256 < |g v - b|) :
    a ^ 4 * b ^ 4 ≤ 𝔼 u : Reveal, 𝔼 i : Bool, f u ^ 4 * g ⟨i, u i⟩ ^ 4 := by
  have h := ForMathlib.Fintype.le_card_mul_expect (fun t => (g t - b) ^ 2) (fun _ => sq_nonneg _) v
  have he := Fintype.expect_sub_expect_sq g
  rw [hgb] at he
  rw [he, show Fintype.card Probe = 16 by decide, Nat.cast_ofNat] at h
  have hv' := pow_le_pow_left₀ (by positivity : 0 ≤ b / 256) hv.le 2
  rw [sq_abs] at hv'
  have h₂ : (1 + 1 / 1048576) * b ^ 2 ≤ 𝔼 t, g t ^ 2 := by linarith only [h, hv']
  let r : ℝ := 1 - 1 / 2 ^ 32
  have hr : 0 ≤ r := by norm_num [r]
  have h₄ : ((1 + 1 / 1048576) * b ^ 2) ^ 2 ≤ 𝔼 t, g t ^ 4 := by
    refine (pow_le_pow_left₀ (by positivity) h₂ 2).trans ?_
    refine (sq_expect_le_expect_sq univ (fun t => g t ^ 2)).trans_eq ?_
    exact expect_congr rfl fun _ _ => (pow_mul _ 2 2).symm
  calc
    _ ≤ (r * a) ^ 4 * ((1 + 1 / 1048576) * b ^ 2) ^ 2 := by
      rw [show (r * a) ^ 4 * ((1 + 1 / 1048576) * b ^ 2) ^ 2 =
        (r ^ 4 * (1 + 1 / 1048576) ^ 2) * (a ^ 4 * b ^ 4) by ring]
      exact le_mul_of_one_le_left (by positivity) (by norm_num [r])
    _ ≤ (r * a) ^ 4 * (𝔼 t, g t ^ 4) :=
      mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ ≤ _ := by
      rw [← probe_mean (fun t => g t ^ 4)]
      simp only [mul_expect]
      refine expect_le_expect fun u _ => expect_le_expect fun i _ => ?_
      have hu : r * a ≤ f u := by
        unfold r
        linarith only [(abs_le.mp (hf u)).1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu _) (by positivity)

/-- One step of the one-sided hitting estimate. A shared random tag gives a
fourth-moment lower bound with a loss only on the side seeing both tags. -/
theorem tag_step (f : Reveal → ℝ) (g : Probe → ℝ)
    (hf : ∀ u, 0 ≤ f u) (hg : ∀ v, g v ∈ Set.Icc 0 1) :
    (𝔼 u, f u) ^ 4 * (𝔼 v, g v) ^ 4 ≤
      (𝔼 u : Reveal, 𝔼 i : Bool, f u ^ 4 * g ⟨i, u i⟩ ^ 4) +
        (2 : ℝ) ^ 256 * (𝔼 u, (f u - 𝔼 w, f w) ^ 4) := by
  let a := 𝔼 u, f u
  let b := 𝔼 v, g v
  have ha : 0 ≤ a := expect_nonneg fun u _ => hf u
  have hb : 0 ≤ b := expect_nonneg fun v _ => (hg v).1
  by_cases h : ∀ u, |f u - a| ≤ a / 2 ^ 32
  · apply le_add_of_le_of_nonneg _
      (mul_nonneg (by positivity) (expect_nonneg fun _ _ => by positivity))
    by_cases hg' : ∀ v, |g v - b| ≤ b / 256
    · exact local_step f g ha hb rfl rfl (fun u => by linarith only [ha, h u]) hg'
    · push Not at hg'
      obtain ⟨v, hv⟩ := hg'
      exact probe_large ha hb rfl h hv
  · push Not at h
    obtain ⟨u, hu⟩ := h
    apply le_add_of_nonneg_of_le
      (expect_nonneg fun _ _ => expect_nonneg fun _ _ => by positivity)
    have h₁ : b ≤ 1 := expect_le univ_nonempty fun v _ => (hg v).2
    have h₂ := ForMathlib.Fintype.le_card_mul_expect
      (fun t => (f t - a) ^ 4) (fun _ => by positivity) u
    rw [show Fintype.card Reveal = 64 by decide, Nat.cast_ofNat] at h₂
    have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ a / 2 ^ 32) hu.le 4
    rw [Even.pow_abs (show Even 4 from ⟨2, rfl⟩)] at h₃
    calc
      _ ≤ a ^ 4 * 1 ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h₁ _) (by positivity)
      _ ≤ _ := by
        change _ ≤ _ * (𝔼 t, (f t - a) ^ 4)
        linarith only [h₂, h₃, show 0 ≤ (f u - a) ^ 4 by positivity]

end Cslib.Communication.Lifting
