/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.TagStep
import CslibFrontier.Foundations.Data.Finset.Expect.Bounds
import CslibFrontier.Foundations.Data.Finset.ExpectResample
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

/-!
# Tensorization of the reveal inequality

Average out one coordinate in both functions. The local inequality charges the resulting
error to the fourth moment of that coordinate's centered part of the first function.
Averaging decreases all the remaining error terms by Jensen's inequality.

## Main results

* `Cslib.Communication.Lifting.tag_product` bounds the expectation on coupled inputs
  from below by the fourth powers of the two means minus a sum of errors.
* `Cslib.Communication.Lifting.exists_tag_product_pos` extracts a coupled pair in the
  two supports when the error is small enough.
-/

public section

namespace Cslib.Communication.Lifting

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def avgAt {α : Type} [Fintype α] (f : (ι → α) → ℝ)
    (i : ι) (x : ι → α) : ℝ :=
  𝔼 a, f (Function.update x i a)

omit [Fintype ι] in
private theorem avgAt_range {α : Type} [Fintype α] [Nonempty α] {f : (ι → α) → ℝ}
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (i : ι) (x : ι → α) :
    avgAt f i x ∈ Set.Icc 0 1 :=
  ForMathlib.Fintype.expect_mem_Icc fun _ => hf _

private theorem avgAt_mean {α : Type} [Fintype α] [Nonempty α] (f : (ι → α) → ℝ)
    (i : ι) : (𝔼 x, avgAt f i x) = 𝔼 x, f x := Fintype.expect_expect_update f i

omit [Fintype ι] in
private theorem avgAt_support {α : Type} [Fintype α] {f : (ι → α) → ℝ}
    {s : Finset ι} {i : ι} (hf : ∀ x y : ι → α, (∀ j ∈ insert i s, x j = y j) → f x = f y)
    (x y : ι → α) (h : ∀ j ∈ s, x j = y j) : avgAt f i x = avgAt f i y := by
  refine expect_congr rfl fun a _ => hf _ _ fun j hj => ?_
  by_cases e : j = i
  · simp [e]
  rw [Function.update_of_ne e, Function.update_of_ne e]
  exact h j ((mem_insert.mp hj).resolve_left e)

private noncomputable def centeredFourth (f : (ι → Reveal) → ℝ) (i : ι) :=
  𝔼 x, (f x - avgAt f i x) ^ 4

private theorem centeredFourth_avgAt (f : (ι → Reveal) → ℝ) {i j : ι} (h : i ≠ j) :
    centeredFourth (avgAt f i) j ≤ centeredFourth f j := by
  unfold centeredFourth
  rw [← Fintype.expect_expect_update (fun x => (f x - avgAt f j x) ^ 4) i]
  refine expect_le_expect fun x _ => ?_
  have he : avgAt (avgAt f i) j x = 𝔼 r, avgAt f j (Function.update x i r) := by
    unfold avgAt
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
      congrArg f (Function.update_comm h.symm _ _ _)
  rw [he, avgAt, ← expect_sub_distrib]
  let a (r : Reveal) := f (Function.update x i r) - avgAt f j (Function.update x i r)
  exact pow_two_pow_expect_le_expect_pow_two_pow univ a 2

private def joint (u : ι → Reveal) (b : ι → Bool) : ι → Probe :=
  fun j => ⟨b j, u j (b j)⟩

omit [Fintype ι] in
private theorem joint_update (u : ι → Reveal) (b : ι → Bool) (i : ι)
    (r : Reveal) (t : Bool) :
    joint (Function.update u i r) (Function.update b i t) =
      Function.update (joint u b) i ⟨t, r t⟩ := by
  funext j
  by_cases e : j = i
  · simp [joint, e]
  simp [joint, e]

private theorem joint_resample (F : (ι → Reveal) → (ι → Probe) → ℝ) (i : ι) :
    (𝔼 u, 𝔼 b, 𝔼 r : Reveal, 𝔼 t : Bool,
      F (Function.update u i r) (Function.update (joint u b) i ⟨t, r t⟩)) =
    𝔼 u, 𝔼 b, F u (joint u b) := by
  simp only [← joint_update]
  refine Eq.trans ?_ (Fintype.expect_expect_update (fun u => 𝔼 b, F u (joint u b)) i)
  refine expect_congr rfl fun u _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun r _ => Fintype.expect_expect_update
    (fun b => F (Function.update u i r) (joint (Function.update u i r) b)) i

private noncomputable def pairedFourth (f : (ι → Reveal) → ℝ) (g : (ι → Probe) → ℝ) :=
  𝔼 u, 𝔼 b, f u ^ 4 * g (joint u b) ^ 4

private theorem step_avg (f : (ι → Reveal) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hg : ∀ x, g x ∈ Set.Icc 0 1) (i : ι) :
    pairedFourth (avgAt f i) (avgAt g i) ≤
      pairedFourth f g + (2 : ℝ) ^ 256 * centeredFourth f i := by
  calc
    _ ≤ 𝔼 u, 𝔼 b,
        ((𝔼 r : Reveal, 𝔼 t : Bool, f (Function.update u i r) ^ 4 *
            g (Function.update (joint u b) i ⟨t, r t⟩) ^ 4) +
          (2 : ℝ) ^ 256 * (𝔼 r, (f (Function.update u i r) - avgAt f i u) ^ 4)) := by
      refine expect_le_expect fun u _ => expect_le_expect fun b _ => ?_
      exact tag_step (fun r => f (Function.update u i r))
        (fun v => g (Function.update (joint u b) i v)) (fun _ => (hf _).1) (fun _ => hg _)
    _ = _ := by
      simp only [expect_add_distrib, Fintype.expect_const (ι := ι → Bool)]
      refine congrArg₂ (· + ·) (joint_resample (fun u v => f u ^ 4 * g v ^ 4) i) ?_
      rw [← mul_expect]
      congr 1
      unfold centeredFourth
      rw [← Fintype.expect_expect_update (fun u => (f u - avgAt f i u) ^ 4) i]
      simp only [avgAt, Function.update_idem]

private theorem tensor (s : Finset ι) (f : (ι → Reveal) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) (hg : ∀ x, g x ∈ Set.Icc 0 1)
    (sf : ∀ x y, (∀ j ∈ s, x j = y j) → f x = f y)
    (sg : ∀ x y, (∀ j ∈ s, x j = y j) → g x = g y) :
    (𝔼 u, f u) ^ 4 * (𝔼 v, g v) ^ 4 ≤
      pairedFourth f g + (2 : ℝ) ^ 256 * ∑ i ∈ s, centeredFourth f i := by
  induction s using Finset.induction_on generalizing f g with
  | empty =>
    have hfa (u) := sf u (fun _ _ => ⟨0, false⟩) (by simp)
    have hga (v) := sg v (fun _ => ⟨false, ⟨0, false⟩⟩) (by simp)
    simp only [pairedFourth, hfa, hga, Fintype.expect_const, sum_empty, mul_zero, add_zero, le_refl]
  | @insert i s hi ih =>
    have h := ih (avgAt f i) (avgAt g i) (avgAt_range hf _) (avgAt_range hg _)
      (avgAt_support sf) (avgAt_support sg)
    rw [avgAt_mean, avgAt_mean] at h
    refine h.trans ?_
    rw [sum_insert hi, mul_add, ← add_assoc]
    refine add_le_add (step_avg f g hf hg i) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact sum_le_sum fun j hj => centeredFourth_avgAt f (fun e => hi (e.symm ▸ hj))

/-- **Product reveal inequality.** Sample two independent tags per coordinate, then reveal
one of them with its index. The mean product of any two tests in `[0,1]` on these correlated
inputs is at least the product of the fourth powers of their means, up to an error controlled
by the sum of coordinatewise centered fourth moments of the first test. -/
theorem tag_product (f : (ι → Reveal) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ u, f u ∈ Set.Icc 0 1) (hg : ∀ v, g v ∈ Set.Icc 0 1) :
    (𝔼 u, f u) ^ 4 * (𝔼 v, g v) ^ 4 ≤
      (𝔼 u : ι → Reveal, 𝔼 b : ι → Bool, f u * g (fun i => ⟨b i, u i (b i)⟩)) +
        (2 : ℝ) ^ 256 * ∑ i : ι, 𝔼 u, (f u - 𝔼 r, f (Function.update u i r)) ^ 4 := by
  have h := tensor univ f g hf hg (fun x y e => congrArg f (funext fun j => e j (mem_univ j)))
    (fun x y e => congrArg g (funext fun j => e j (mem_univ j)))
  refine h.trans (add_le_add_left ?_ _)
  refine expect_le_expect fun u _ => expect_le_expect fun b _ => ?_
  have hu := hf u
  have hv := hg (joint u b)
  exact mul_le_mul (pow_le_of_le_one hu.1 hu.2 (by decide))
    (pow_le_of_le_one hv.1 hv.2 (by decide)) (pow_nonneg hv.1 _) hu.1

/-- If the error bound is strictly smaller than the product of fourth powers of the means,
the reveal test and the probe test are simultaneously positive for some choice of sides. -/
theorem exists_tag_product_pos (f : (ι → Reveal) → ℝ) (g : (ι → Probe) → ℝ)
    (hf : ∀ u, f u ∈ Set.Icc 0 1) (hg : ∀ v, g v ∈ Set.Icc 0 1)
    {err : ι → ℝ} (herr : ∀ i, (𝔼 u, (f u - 𝔼 r, f (Function.update u i r)) ^ 4) ≤ err i)
    (h : (2 : ℝ) ^ 256 * ∑ i, err i < (𝔼 u, f u) ^ 4 * (𝔼 v, g v) ^ 4) :
    ∃ (u : ι → Reveal) (b : ι → Bool), 0 < f u ∧ 0 < g (fun i => ⟨b i, u i (b i)⟩) := by
  have hs := sum_le_sum (s := univ) fun i _ => herr i
  have hpos := pos_of_lt_add_left
    ((mul_le_mul_of_nonneg_left hs (show 0 ≤ (2 : ℝ) ^ 256 by positivity)).trans_lt
      (h.trans_le (tag_product f g hf hg)))
  obtain ⟨u, _, hpos⟩ := exists_lt_of_lt_expect univ_nonempty hpos
  obtain ⟨b, _, hpos⟩ := exists_lt_of_lt_expect univ_nonempty hpos
  exact ⟨u, b, pos_of_mul_pos_left hpos (hg _).1, pos_of_mul_pos_right hpos (hf _).1⟩

end Cslib.Communication.Lifting
