/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

/-!
# Counting levels in powers of binary forests

The rank witnesses need a nonempty weight class below the maximum level with
a rapidly decreasing upper tail. Maximizing the tail multiplied by a geometric
weight finds such a class whenever a slightly higher moment is bounded.

## Main results

* `exists_level_count` gives tail decay at rate `2/3` for the complete binary tree.
* `Spaced.exists_level_count` gives rate `8/9` for a forest branching every fourth level.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

/-- The weight of a tuple of vertices is the sum of their individual levels. -/
@[expose] def wt {ι V : Type*} [Fintype ι] (level : V → ℕ) (x : ι → V) : ℕ :=
  ∑ i, level (x i)

-- The higher moment forces the maximum of the weighted tail below H.
private theorem exists_max_tail {X : Type*} [Fintype X] (f : X → ℕ) {H p : ℕ}
    (hp : 0 < p) {q r : ℝ} (hq : 1 < q) (hr : ((p : ℝ) + 1) / p * q = r)
    (h : ∑ x, r ^ f x < q ^ H * Fintype.card X) :
    ∃ K < H, 0 < #{x | K ≤ f x} ∧ ∀ a : ℕ,
      #{x | K + a ≤ f x} * (p + 1) ^ a ≤ #{x | K ≤ f x} * p ^ a := by
  have hq' : 0 < q := zero_lt_one.trans hq
  have hr' : 1 ≤ r := by
    rw [← hr]
    exact one_le_mul_of_one_le_of_one_le ((le_div_iff₀ (by positivity)).2 (by simp)) hq.le
  have hr0 : 0 < r := zero_lt_one.trans_le hr'
  let score (k : ℕ) := (#{x | k ≤ f x} : ℝ) * (((p : ℝ) + 1) / p) ^ k
  have hzero : score 0 = Fintype.card X := by simp [score]
  have hfar (k : ℕ) (hk : H ≤ k) : score k < score 0 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ q ^ k)
    calc
      _ = (#{x | k ≤ f x} : ℝ) * r ^ k := by
        unfold score
        rw [mul_assoc, ← mul_pow, hr]
      _ ≤ ∑ x ∈ univ.filter (fun x => k ≤ f x), r ^ f x := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun x hx => pow_le_pow_right₀ hr' (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ < _ := h
      _ ≤ score 0 * q ^ k := by
        rw [hzero, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hk) (by positivity)
  obtain ⟨K, _, hmax⟩ :=
    exists_max_image (range (H + 1)) score ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  have h0 := hmax 0 (mem_range.mpr (Nat.succ_pos _))
  refine ⟨K, lt_of_not_ge fun hK => (hfar K hK).not_ge h0, ?_, fun a => ?_⟩
  · by_contra! hK
    have hz := (hfar H le_rfl).trans_le h0
    rw [show score K = 0 by simp [score, Nat.eq_zero_of_le_zero hK]] at hz
    exact (show 0 ≤ score H from by unfold score; positivity).not_gt hz
  have hb : score (K + a) ≤ score K := by
    rcases lt_or_ge (K + a) H with ha | ha
    · exact hmax _ (mem_range.mpr (Nat.lt_succ_of_lt ha))
    · exact (hfar _ ha).le.trans h0
  unfold score at hb
  rw [pow_add, mul_comm (_ ^ K) (_ ^ a), ← mul_assoc] at hb
  have hc := le_of_mul_le_mul_right hb (by positivity)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hc
  exact_mod_cast hc

-- Tensorize the one-coordinate moment, then charge the whole tail to its first slice.
private theorem count_of_moment (ι : Type*) [Fintype ι] [DecidableEq ι]
    (V : ℕ → Type*) [∀ H, Fintype (V H)] (level : ∀ H, V H → ℕ)
    (hne : ∀ H, Nonempty (V H)) (a : ℕ) {p : ℕ}
    (hp : 0 < p) {q r B : ℝ} (hq : 1 < q) (hr : ((p : ℝ) + 1) / p * q = r)
    (moment : ∀ H, ∑ v, r ^ level H v ≤ B * Fintype.card (V H)) :
    ∃ H K : ℕ, K < H ∧ 0 < #{x : ι → V H | wt (level H) x = K} ∧
      #{x : ι → V H | K + a ≤ wt (level H) x} * (p + 1) ^ a ≤
        #{x : ι → V H | wt (level H) x = K} * p ^ a * (p + 1) := by
  obtain ⟨H, hH⟩ := pow_unbounded_of_one_lt (B ^ Fintype.card ι) hq
  have := hne H
  have hm := moment H
  have hc : 0 < Fintype.card (ι → V H) := Fintype.card_pos
  have hq' : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := by rw [← hr]; positivity
  have h : ∑ x : ι → V H, r ^ wt (level H) x ≤ B ^ Fintype.card ι * Fintype.card (ι → V H) := by
    have hprod := Fintype.prod_sum (fun _ : ι => fun v : V H => r ^ level H v)
    simp only [prod_const, card_univ, prod_pow_eq_pow_sum] at hprod
    unfold wt
    rw [Fintype.card_fun, Nat.cast_pow, ← mul_pow, ← hprod]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hm _
  obtain ⟨K, hK, hpos, hmax⟩ := exists_max_tail (fun x : ι → V H => wt (level H) x) hp hq hr
    (h.trans_lt (mul_lt_mul_of_pos_right hH (by positivity)))
  have hadd : #{x : ι → V H | K + 1 ≤ wt (level H) x} + #{x : ι → V H | wt (level H) x = K} =
      #{x : ι → V H | K ≤ wt (level H) x} := by
    have h := card_filter_add_card_filter_not (s := {x : ι → V H | K ≤ wt (level H) x})
      (fun x => K + 1 ≤ wt (level H) x)
    rw [filter_filter, filter_filter] at h
    convert h using 2 <;> congr 1 <;> ext x <;> simp <;> omega
  have hle : #{x : ι → V H | K ≤ wt (level H) x} ≤
      #{x : ι → V H | wt (level H) x = K} * (p + 1) := by
    have h1 := hmax 1
    rw [pow_one, pow_one, ← hadd, add_mul, mul_add, mul_one] at h1
    rw [← hadd, mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.le_of_add_le_add_left h1) _
  refine ⟨H, K, hK, ?_, (hmax a).trans ?_⟩
  · by_contra! hs
    rw [Nat.eq_zero_of_le_zero hs, zero_mul] at hle
    exact hpos.not_ge hle
  · rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ hle

/-- At level `j` the vertices of a complete binary tree of height `H` have
horizontal indices from `0` to `2^(H-j)-1`, in left-to-right order. -/
abbrev Vertex (H : ℕ) := Σ j : Fin (H + 1), Fin (2 ^ (H - j.val))

/-- Height above the leaves. -/
@[expose] def level {H : ℕ} (x : Vertex H) : ℕ := x.1.val

private theorem moment_level (H : ℕ) :
    ∑ v : Vertex H, (7 / 4 : ℝ) ^ level v ≤ 8 * (Fintype.card (Vertex H) : ℝ) := by
  have hle : 2 ^ H ≤ Fintype.card (Vertex H) := by
    rw [Fintype.card_sigma]
    simpa using single_le_sum (s := univ) (f := fun j : Fin (H + 1) =>
      Fintype.card (Fin (2 ^ (H - j.val)))) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hgeom : ∑ j : Fin (H + 1), (7 / 8 : ℝ) ^ j.val ≤ 8 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (7 / 8 : ℝ) ^ i), range_eq_Ico]
    exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)
  calc
    _ = ∑ j : Fin (H + 1), (2 : ℝ) ^ H * (7 / 8 : ℝ) ^ j.val := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      simp only [level, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_sub₀ _ (by norm_num) (Nat.le_of_lt_succ j.isLt), mul_assoc, ← inv_pow,
        ← mul_pow]
      norm_num
    _ = (∑ j : Fin (H + 1), (7 / 8 : ℝ) ^ j.val) * (2 : ℝ) ^ H := by
      rw [← mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul hgeom (by exact_mod_cast hle) (by positivity) (by norm_num)

/-- Some complete binary tree admits a nonempty tuple level `K` below its height,
with at most `3 * (2/3)^a` times as many tuples at weight at least `K+a` as at `K`.
Clearing denominators makes the estimate directly usable for comparing matrix ranks. -/
theorem exists_level_count (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ℕ) :
    ∃ H K : ℕ, K < H ∧ 0 < #{x : ι → Vertex H | wt level x = K} ∧
      #{x : ι → Vertex H | K + a ≤ wt level x} * 3 ^ a ≤
        #{x : ι → Vertex H | wt level x = K} * 2 ^ a * 3 := by
  exact count_of_moment ι Vertex (@level) (fun _ => ⟨⟨0, ⟨0, by positivity⟩⟩⟩)
    a (p := 2) (by decide) (by norm_num : (1 : ℝ) < 7 / 6) (by norm_num) moment_level

namespace Spaced

/-- At level `j` the vertices of a height-`H` forest branching every fourth level have
horizontal indices from `0` to `2^(H-⌈j/4⌉)-1`, in left-to-right order. -/
abbrev Vertex (H : ℕ) := Σ j : Fin (H + 1), Fin (2 ^ (H - (j.val + 3) / 4))

/-- Height above the leaves. -/
@[expose] def level {H : ℕ} (x : Vertex H) : ℕ := x.1.val

private theorem moment_level (H : ℕ) :
    ∑ v : Vertex H, (7 / 6 : ℝ) ^ level v ≤ 100 * (Fintype.card (Vertex H) : ℝ) := by
  have hle : 2 ^ H ≤ Fintype.card (Vertex H) := by
    rw [Fintype.card_sigma]
    simpa using single_le_sum (s := univ) (f := fun j : Fin (H + 1) =>
      Fintype.card (Fin (2 ^ (H - (j.val + 3) / 4)))) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  have hgeom : ∑ j : Fin (H + 1), (99 / 100 : ℝ) ^ j.val ≤ 100 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (99 / 100 : ℝ) ^ i), range_eq_Ico]
    exact (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (by norm_num)
  calc
    _ ≤ ∑ j : Fin (H + 1), (2 : ℝ) ^ H * (99 / 100 : ℝ) ^ j.val := by
      rw [Fintype.sum_sigma]
      refine sum_le_sum fun j _ => ?_
      simp only [level, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
      let k := (j.val + 3) / 4
      have hk : k ≤ H := by unfold k; omega
      have h : (7 / 6 : ℝ) ^ j.val ≤ 2 ^ k * (99 / 100 : ℝ) ^ j.val := by
        rw [← div_le_iff₀ (by positivity), ← div_pow]
        calc
          _ ≤ ((7 / 6 : ℝ) / (99 / 100)) ^ (4 * k) :=
            pow_le_pow_right₀ (by norm_num) (by unfold k; omega)
          _ ≤ 2 ^ k := by
            rw [pow_mul]
            exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2 : ℝ) ^ (H - k))).trans
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
    _ = (∑ j : Fin (H + 1), (99 / 100 : ℝ) ^ j.val) * (2 : ℝ) ^ H := by
      rw [← mul_sum, mul_comm]
    _ ≤ _ := mul_le_mul hgeom (by exact_mod_cast hle) (by positivity) (by norm_num)

/-- Some forest branching every fourth level admits a nonempty tuple level `K` below its height,
with at most `9 * (8/9)^a` times as many tuples at weight at least `K+a` as at `K`.
Clearing denominators makes the estimate directly usable for comparing matrix ranks. -/
theorem exists_level_count (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ℕ) :
    ∃ H K : ℕ, K < H ∧ 0 < #{x : ι → Vertex H | wt level x = K} ∧
      #{x : ι → Vertex H | K + a ≤ wt level x} * 9 ^ a ≤
        #{x : ι → Vertex H | wt level x = K} * 8 ^ a * 9 := by
  exact count_of_moment ι Vertex (@level) (fun _ => ⟨⟨0, ⟨0, by positivity⟩⟩⟩)
    a (p := 8) (by decide) (by norm_num : (1 : ℝ) < 28 / 27) (by norm_num) moment_level

end Spaced

end Cslib.Communication.Lifting
