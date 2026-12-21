/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.LittlewoodOfford

/-!
# Exponential Littlewood–Offord Anti-Concentration for `2`-Lacunary Weights

Proves scale-invariant `2`-lacunary (`2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|`) exponential
anti-concentration `≤ 2 ^ |ι| / 2 ^ #S` for Boolean linear forms
(`card_filter_sum_bool_le_of_twoLacunary`) and the geometric strict-rank sum bound
`∑ i ∈ S, 1 / 2 ^ #{j ∈ S | |a i| < |a j|} ≤ 2` (`sum_inv_two_pow_strictRank_le`), improving
Erdős–Littlewood–Offord (`1 / √(#S + 1)` and `2 √#S`) in the lacunary regime.

## References

* P. Erdős, *On a lemma of Littlewood and Offord* [Erdos1945].
-/

public section
namespace Cslib.Combinatorics.LittlewoodOfford
open Finset

private theorem lt_of_le_lacunary {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hl : 2 * x ≤ y ∨ 2 * y ≤ x) : x < y := by
  rcases hl with h | h <;> linarith

/-- For `2`-lacunary positive magnitudes on `A` with lower bound `δ`, the sum of weights strictly
below `|a i|` is at most `|a i| - δ`. -/
theorem sum_lt_le_sub_of_twoLacunary {ι : Type*} (a : ι → ℝ) (A : Finset ι)
    {δ : ℝ} (hp : ∀ j ∈ A, 0 < |a j|) (hδ : ∀ j ∈ A, δ ≤ |a j|)
    (hl : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|) :
    ∀ i ∈ A, ∑ j ∈ A.filter (|a ·| < |a i|), |a j| ≤ |a i| - δ := fun i hi => by
  classical
  induction hc : #(A.filter (|a ·| < |a i|)) using Nat.strong_induction_on generalizing i with
  | _ k ih =>
    set U := A.filter (|a ·| < |a i|)
    rcases U.eq_empty_or_nonempty with h | h
    · simp [h, hδ i hi]
    obtain ⟨j₀, hj₀, hm⟩ := U.exists_max_image (|a ·|) h
    obtain ⟨hA, hlt⟩ := mem_filter.mp hj₀
    have her : U.erase j₀ = A.filter (|a ·| < |a j₀|) := by
      ext j
      simp only [U, mem_erase, mem_filter]
      exact ⟨fun ⟨hn, hAj, hj⟩ => ⟨hAj, lt_of_le_lacunary (hp j hAj)
          (hm j (mem_filter.mpr ⟨hAj, hj⟩)) (hl j hAj j₀ hA hn)⟩,
        fun ⟨hAj, hj⟩ => ⟨fun e => lt_irrefl _ (e ▸ hj), hAj, hj.trans hlt⟩⟩
    rw [← add_sum_erase _ _ hj₀, her]
    linarith [(hl j₀ hA i hi fun e => lt_irrefl _ (e ▸ hlt)).resolve_right (by linarith [hp j₀ hA]),
      ih _ (hc ▸ her ▸ card_erase_lt_of_mem hj₀) j₀ hA rfl]

/-- **Exponential `2`-lacunary Littlewood–Offord bound**: on a `2`-lacunary set `S` with
`∀ i ∈ S, δ ≤ |a i|`, any diameter-`< δ` predicate `P` holds for at most `2 ^ |ι| / 2 ^ #S`
Boolean vectors. -/
theorem card_filter_sum_bool_le_of_twoLacunary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (S : Finset ι) {δ : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hδ : ∀ i ∈ S, δ ≤ |a i|)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|)
    (hP : ∀ x y, P x → P y → |x - y| < δ) :
    (#{w : ι → Bool | P (∑ i : ι, a i * (w i).toNat)} : ℝ) ≤
      (2 : ℝ) ^ Fintype.card ι / (2 : ℝ) ^ #S := by
  classical
  rcases le_or_gt δ 0 with hδ0 | hδ0
  · rw [filter_false_of_mem fun _ _ hw => hδ0.not_gt (by simpa using hP _ _ hw hw),
      card_empty, Nat.cast_zero]
    positivity
  rw [le_div_iff₀ (by positivity), ← Nat.sub_add_cancel (card_le_univ S), pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  norm_cast
  refine (card_le_card_of_injOn (fun w (i : {i // i ∉ S}) => w i.val) (fun _ _ => mem_univ _)
    fun w₁ hw₁ w₂ hw₂ hcompl => by_contra fun hne => ?_).trans_eq
    (by simp [Fintype.card_subtype_compl])
  set D : Finset ι := S.filter fun i => w₁ i ≠ w₂ i
  have hD_out : ∀ i ∉ D, w₁ i = w₂ i := fun i hi =>
    if hiS : i ∈ S then by simpa [D, hiS] using hi else congrFun hcompl ⟨i, hiS⟩
  obtain ⟨m, hmD, hmax⟩ := D.exists_max_image (|a ·|) <|
    let ⟨i, hi⟩ := Function.ne_iff.mp hne
    ⟨i, by_contra fun h => hi (hD_out i h)⟩
  have hda {b₁ b₂ : Bool} (h : b₁ ≠ b₂) (x : ℝ) : |x * b₁.toNat - x * b₂.toNat| = |x| := by
    cases b₁ <;> cases b₂ <;> simp at h ⊢
  have htail : |∑ j ∈ D.erase m, (a j * (w₁ j).toNat - a j * (w₂ j).toNat)| ≤ |a m| - δ :=
    (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun j hj => (hda (mem_filter.mp (mem_of_mem_erase hj)).2 _).le).trans <|
      (sum_le_sum_of_subset_of_nonneg (fun j hj => let ⟨hn, hjD⟩ := mem_erase.mp hj
          mem_filter.mpr ⟨(mem_filter.mp hjD).1, lt_of_le_lacunary
            (hδ0.trans_le (hδ _ (mem_filter.mp hjD).1)) (hmax j hjD)
            (hl _ (mem_filter.mp hjD).1 _ (mem_filter.mp hmD).1 hn)⟩)
        fun _ _ _ => abs_nonneg _).trans <|
      sum_lt_le_sub_of_twoLacunary a S (fun j hj => hδ0.trans_le (hδ j hj))
        hδ hl m (mem_filter.mp hmD).1
  have hlt := hP _ _ (mem_filter.mp hw₁).2 (mem_filter.mp hw₂).2
  rw [← sum_sub_distrib, ← sum_subset (subset_univ D) fun i _ hi => by simp [hD_out i hi],
    ← add_sum_erase _ _ hmD] at hlt
  linarith [abs_sub_abs_le_abs_add (a m * (w₁ m).toNat - a m * (w₂ m).toNat)
    (∑ j ∈ D.erase m, (a j * (w₁ j).toNat - a j * (w₂ j).toNat)), hda (mem_filter.mp hmD).2 (a m)]

/-- Geometric strict-rank sum bound for `2`-lacunary weights:
`∑ i ∈ S, 1 / 2 ^ #{j ∈ S | |a i| < |a j|} ≤ 2`. -/
theorem sum_inv_two_pow_strictRank_le {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    (hp : ∀ i ∈ S, 0 < |a i|)
    (hl : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * |a i| ≤ |a j| ∨ 2 * |a j| ≤ |a i|) :
    (∑ i ∈ S, (1 : ℝ) / (2 : ℝ) ^ #{j ∈ S | |a i| < |a j|}) ≤ 2 := by
  classical
  induction hn : #S generalizing S with
  | zero => simp [card_eq_zero.mp hn]
  | succ m ih =>
    obtain ⟨i₀, hi₀, hm⟩ := S.exists_max_image (|a ·|) (card_pos.mp (by omega))
    rw [← add_sum_erase _ _ hi₀, filter_false_of_mem fun j hj => not_lt.mpr (hm j hj),
      sum_congr rfl fun i hi => by
        obtain ⟨hne, hiS⟩ := mem_erase.mp hi
        have hlt := lt_of_le_lacunary (hp i hiS) (hm i hiS) (hl i hiS i₀ hi₀ hne)
        rw [← card_erase_add_one (mem_filter.2 ⟨hi₀, hlt⟩), ← filter_erase, pow_succ',
          ← one_div_mul_one_div],
      ← mul_sum]
    simp only [card_empty, pow_zero, div_one]
    linarith [ih (S.erase i₀) (fun _ h => hp _ (mem_of_mem_erase h))
      (fun _ h₁ _ h₂ => hl _ (mem_of_mem_erase h₁) _ (mem_of_mem_erase h₂))
      (by simp [card_erase_of_mem hi₀, hn])]

end Cslib.Combinatorics.LittlewoodOfford
