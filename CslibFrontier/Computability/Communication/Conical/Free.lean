/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Basic
public import CslibFrontier.Computability.Communication.Conical.Sampling
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free coordinates in conical lifting

This original construction assigns a quarter of the mass to a sample on each side
and splits the remaining half between two signs. The sample mean reduces the cost
of a large density. The sample maximum controls the bias on the opposite side.
The vectors below incorporate square roots of the atom masses, so the resulting
identities and bounds use ordinary finite sums.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

/-- The two sample spaces and the independent sign of a free coordinate. -/
abbrev FreeIndex (X Y : Type) := ((Fin 100 → X) ⊕ (Fin 100 → Y)) ⊕ Bool

variable {I J : Type} [Fintype I] [Fintype J]

private noncomputable def pack (f : I → ℝ) (g : J → ℝ) (a b : ℝ) : (I ⊕ J) ⊕ Bool → ℝ
  | .inl (.inl i) => √((Fintype.card I : ℝ)⁻¹) * f i / 2
  | .inl (.inr j) => √((Fintype.card J : ℝ)⁻¹) * g j / 2
  | .inr true => a / 2
  | .inr false => b / 2

private theorem weighted_sum (f g : I → ℝ) :
    (∑ i, (√((Fintype.card I : ℝ)⁻¹) * f i / 2) *
      (√((Fintype.card I : ℝ)⁻¹) * g i / 2)) = (𝔼 i, f i * g i) / 4 := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, div_eq_mul_inv,
    sum_mul, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have h := Real.sq_sqrt (show 0 ≤ (Fintype.card I : ℝ)⁻¹ by positivity)
  linear_combination f i * g i / 4 * h

private theorem pack_mul (f h : I → ℝ) (g k : J → ℝ) (a b c d : ℝ) :
    (∑ i, pack f g a b i * pack h k c d i) =
      ((𝔼 i, f i * h i) + (𝔼 j, g j * k j) + a * c + b * d) / 4 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, pack, weighted_sum]
  ring

private theorem pack_nonneg {f : I → ℝ} {g : J → ℝ} {a b : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (i : (I ⊕ J) ⊕ Bool) : 0 ≤ pack f g a b i := by
  rcases i with (i | j) | (_ | _)
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hf i)) (by norm_num)
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hg j)) (by norm_num)
  · exact div_nonneg hb (by norm_num)
  · exact div_nonneg ha (by norm_num)

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The first player's free vector, with the positive sign first. -/
noncomputable def freeA (p : X → ℝ) (a : Y → ℝ) (P m : ℝ) : FreeIndex X Y → ℝ :=
  if P ≤ m / 2 then
    pack (fun _ => 1 + 𝔼 l, sampleMax a l) (fun l => 1 - sampleMax a l)
      (1 + 2 * P / m) (1 - 2 * P / m)
  else
    pack (fun l => 4 * sampleAvg p l) (fun _ => 0) 0 0

private def exchange (X Y : Type) : FreeIndex X Y ≃ FreeIndex Y X :=
  Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.swap true false)

/-- The second player's free vector interchanges the samples and reverses the sign. -/
noncomputable def freeB (q : Y → ℝ) (b : X → ℝ) (Q m : ℝ) (i : FreeIndex X Y) : ℝ :=
  freeA q b Q m (exchange X Y i)

variable {p : X → ℝ} {q : Y → ℝ} {a : Y → ℝ} {b : X → ℝ} {P Q m : ℝ}

theorem freeA_nonneg (hp : Side p a P m) (i : FreeIndex X Y) : 0 ≤ freeA p a P m i := by
  unfold freeA
  split
  · rename_i h
    have hm : 0 < m := by linarith [hp.size]
    refine pack_nonneg (fun _ => add_nonneg zero_le_one ?_)
      (fun l => sub_nonneg.mpr (sampleMax_le_one a hp.bound l)) ?_ ?_ i
    · exact expect_nonneg fun l _ => sampleMax_nonneg a l
    · have := hp.dev
      positivity
    · exact sub_nonneg.mpr ((div_le_iff₀ hm).mpr (by linarith))
  · exact pack_nonneg (fun l => mul_nonneg (by norm_num) (sampleAvg_nonneg p hp.nonneg l))
      (fun _ => le_rfl) le_rfl le_rfl i

theorem freeB_nonneg (hq : Side q b Q m) (i : FreeIndex X Y) : 0 ≤ freeB q b Q m i :=
  freeA_nonneg hq (exchange X Y i)

private theorem pack_sq (f : I → ℝ) (g : J → ℝ) (a b : ℝ) :
    (∑ i, pack f g a b i ^ 2) =
      ((𝔼 i, f i ^ 2) + (𝔼 j, g j ^ 2) + a ^ 2 + b ^ 2) / 4 := by
  simpa only [sq] using pack_mul f f g g a b a b

private theorem freeB_sq (q : Y → ℝ) (b : X → ℝ) (Q m : ℝ) :
    (∑ i, freeB q b Q m i ^ 2) = ∑ i, freeA q b Q m i ^ 2 :=
  Fintype.sum_equiv (exchange X Y) _ _ fun _ => rfl

variable [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
theorem freeA_sq_large (hp : Side p a P m) (hP : m / 2 < P) :
    (∑ i, freeA p a P m i ^ 2) ≤ 4 * (1 + P ^ 2 / 100) := by
  rw [freeA, ite_eq_right hP.not_ge, pack_sq]
  simp only [mul_pow, ← mul_expect, sampleAvg_sq p hp.mean, hp.second, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, expect_const_zero]
  exact le_of_eq (by ring)

omit [Nonempty X] in
theorem freeB_sq_large (hq : Side q b Q m) (hQ : m / 2 < Q) :
    (∑ i, freeB q b Q m i ^ 2) ≤ 4 * (1 + Q ^ 2 / 100) := by
  rw [freeB_sq]
  exact freeA_sq_large hq hQ

theorem freeA_sq_small (hp : Side p a P m) (hP : P ≤ m / 2) :
    (∑ i, freeA p a P m i ^ 2) ≤ 1 + (50 / m ^ 4 + 2 / m ^ 2) * P ^ 2 := by
  have hmean := Finset.sq_expect_le_expect_sq univ (sampleMax a)
  have hsecond := (sampleMax_sq_le a).trans
    (mul_le_mul_of_nonneg_left hp.energy (by norm_num : (0 : ℝ) ≤ 100))
  rw [freeA, ite_eq_left hP, pack_sq, Fintype.expect_const]
  simp only [sub_sq, one_pow, mul_one, expect_add_distrib, expect_sub_distrib,
    Fintype.expect_one, ← mul_expect]
  linear_combination hmean / 4 + hsecond / 2

theorem freeB_sq_small (hq : Side q b Q m) (hQ : Q ≤ m / 2) :
    (∑ i, freeB q b Q m i ^ 2) ≤ 1 + (50 / m ^ 4 + 2 / m ^ 2) * Q ^ 2 := by
  rw [freeB_sq]
  exact freeA_sq_small hq hQ

omit [Nonempty X] [Nonempty Y] in
private theorem exchange_pack (f : (Fin 100 → Y) → ℝ) (g : (Fin 100 → X) → ℝ)
    (c d : ℝ) (i : FreeIndex X Y) :
    pack f g c d (exchange X Y i) = pack g f d c i := by
  rcases i with (i | j) | (_ | _) <;> rfl

/-- The free inner product, including the two mixed cases where the first draw
in a sample represents the entire empirical average. -/
theorem free_mul (hp : Side p a P m) (hq : Side q b Q m) :
    (∑ i, freeA p a P m i * freeB q b Q m i) =
      if P ≤ m / 2 then
        if Q ≤ m / 2 then
          1 - (𝔼 l, sampleMax a l) * (𝔼 l, sampleMax b l) / 2 - 2 * P * Q / m ^ 2
        else 1 - 𝔼 l, q (l 0) * sampleMax a l
      else
        if Q ≤ m / 2 then 1 - 𝔼 l, p (l 0) * sampleMax b l
        else 0 := by
  by_cases hP : P ≤ m / 2 <;> by_cases hQ : Q ≤ m / 2 <;>
    simp only [freeB, freeA, hP, hQ, ite_true, ite_false, exchange_pack, pack_mul]
  · rw [← mul_expect, ← expect_mul]
    simp only [expect_sub_distrib, Fintype.expect_one]
    ring
  · simp only [mul_zero, expect_const_zero, ← mul_assoc]
    rw [show (fun l => (1 - sampleMax a l) * 4 * sampleAvg q l) =
      (fun l => 4 * (sampleAvg q l - sampleAvg q l * sampleMax a l)) from
      funext fun l => by ring, ← mul_expect, expect_sub_distrib, sample_cross,
      sampleAvg_mean, hq.mean]
    ring
  · simp only [zero_mul, expect_const_zero, mul_assoc, ← mul_expect, mul_sub, mul_one,
      expect_sub_distrib, sample_cross, sampleAvg_mean, hp.mean]
    ring
  · simp

end Cslib.Communication.Conical
